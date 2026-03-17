"""Python 3 script to translate a Python file into a JavaScript file."""

import ast
import collections
import enum
import inspect
import math
import re
import sys
import textwrap
import unittest

_OP_DATA = """
    GeneratorExp                1

          Assign                1
       AnnAssign                1
       AugAssign                0
            Expr                0
           Yield                1
       YieldFrom                0
              If                1
             For                0
        AsyncFor                0
           While                0
          Return                1

           Slice                1
       Subscript                0
           Index                1
        ExtSlice                1
    comprehension_target        1
           Tuple                0
  FormattedValue                0

           Comma                1
       NamedExpr                1
          Assert                0
           Raise                0
    call_one_arg                1

          Lambda                1
           IfExp                0

   comprehension                1
              Or   or           1
             And   and          1
             Not   not          1

              Eq   ==           1
              Gt   >            0
             GtE   >=           0
              In   in           0
              Is   is           0
           NotEq   !=           0
              Lt   <            0
             LtE   <=           0
           NotIn   not in       0
           IsNot   is not       0

           BitOr   |            1
          BitXor   ^            1
          BitAnd   &            1
          LShift   <<           1
          RShift   >>           0
             Add   +            1
             Sub   -            0
            Mult   *            1
             Div   /            0
             Mod   %            0
        FloorDiv   //           0
         MatMult   @            0
          PowRHS                1
          Invert   ~            1
            UAdd   +            0
            USub   -            0
             Pow   **           1
           Await                1
             Num                1
        Constant                1
"""

_OP_DATA = [x.split() for x in _OP_DATA.splitlines()]
_OP_DATA = [[x[0], ' '.join(x[1:-1]), int(x[-1]) * 2]
            for x in _OP_DATA if len(x) > 0]
_OP_DATA[0][2] = 1
for index in range(1, len(_OP_DATA)):
    _OP_DATA[index][2] += _OP_DATA[index-1][2]

_PRECEDENCE = enum.IntEnum('_PRECEDENCE', [(x, z) for x, y, z in _OP_DATA])
"""IntEnum mapping string AST class name to integer precedence value."""
_PRECEDENCE_DATA = {}
"""Dictionary mapping ast.AST subclass to integer precedence value."""
_SYMBOL_DATA = {}
"""Dictionary mapping ast.AST subclass to string symbol."""
for x, y, z in _OP_DATA:
    key = getattr(ast, x, None)
    if key is None:
        continue
    _PRECEDENCE_DATA[key] = z
    if len(y) > 0:
        _SYMBOL_DATA[key] = y

_MAX_PRECEDENCE = max(z for x, y, z in _OP_DATA) + 2


def get_op_precedence(obj: ast.AST) -> int:
    """Given an AST node object, returns the precedence.
    """
    return _PRECEDENCE_DATA[type(obj)]


def pretty_source(source):
    """ Prettify the source.
    """

    return ''.join(split_lines(source))


def split_lines(source, maxline=79):
    """Split inputs according to lines.
       If a line is short enough, just yield it.
       Otherwise, fix it.
    """
    result = []
    extend = result.extend
    append = result.append
    line = []
    multiline = False
    count = 0
    for item in source:
        newline = type(item)('\n')
        index = item.find(newline)
        if index:
            line.append(item)
            multiline = index > 0
            count += len(item)
        else:
            if line:
                if count <= maxline or multiline:
                    extend(line)
                else:
                    wrap_line(line, maxline, result)
                count = 0
                multiline = False
                line = []
            append(item)
    return result


def total_length(group, slen=str.__len__):
    return sum(slen(x) for x in group)


def wrap_line(line, maxline=79, result=[]):
    """ We have a line that is too long,
        so we're going to try to wrap it.
    """

    # Extract the indentation

    append = result.append
    extend = result.extend

    indentation = line[0]
    lenfirst = len(indentation)
    indent = lenfirst - len(indentation.lstrip())
    assert indent in (0, lenfirst)
    indentation = line.pop(0) if indent else ''

    # Get splittable/non-splittable groups

    dgroups = delimiter_groups(line)
    unsplittable = dgroups[::2]
    splittable = dgroups[1::2]

    # If the largest non-splittable group won't fit
    # on a line, try to add parentheses to the line.

    if max(total_length(x) for x in unsplittable) > (maxline - indent):
        line = add_parens(line, maxline, indent)
        dgroups = delimiter_groups(line)
        unsplittable = dgroups[::2]
        splittable = dgroups[1::2]

    # Deal with the first (always unsplittable) group, and
    # then set up to deal with the remainder in pairs.

    first = unsplittable[0]
    append(indentation)
    extend(first)
    if not splittable:
        return result
    pos = indent + total_length(first)
    indentation += '    '
    indent += 4
    if indent >= maxline / 2:
        maxline = maxline / 2 + indent

    for sg, nsg in zip(splittable, unsplittable[1:]):

        if sg:
            # If we already have stuff on the line and even
            # the very first item won't fit, start a new line
            if pos > indent and pos + len(sg[0]) > maxline:
                append('\n')
                append(indentation)
                pos = indent

            # Dump lines out of the splittable group
            # until the entire thing fits
            csg = total_length(sg)
            while pos + csg > maxline:
                ready, sg = split_group(sg, pos, maxline)
                if ready[-1].endswith(' '):
                    ready[-1] = ready[-1][:-1]
                extend(ready)
                append('\n')
                append(indentation)
                pos = indent
                csg = total_length(sg)

            # Dump the remainder of the splittable group
            if sg:
                extend(sg)
                pos += csg

        # Dump the unsplittable group, optionally
        # preceded by a linefeed.
        cnsg = total_length(nsg)
        if pos > indent and pos + cnsg > maxline:
            append('\n')
            append(indentation)
            pos = indent
        extend(nsg)
        pos += cnsg


def split_group(source, pos, maxline):
    """ Split a group into two subgroups.  The
        first will be appended to the current
        line, the second will start the new line.

        Note that the first group must always
        contain at least one item.

        The original group may be destroyed.
    """
    first = []
    source.reverse()
    while source:
        tok = source.pop()
        first.append(tok)
        pos += len(tok)
        if source:
            tok = source[-1]
            allowed = (maxline + 1) if tok.endswith(' ') else (maxline - 4)
            if pos + len(tok) > allowed:
                break

    source.reverse()
    return first, source


_BEGIN_DELIM = frozenset('([{')
_END_DELIM = frozenset(list(')]}') + ['):'])


def delimiter_groups(line: list) -> list:
    """Split a line into alternating groups.
       The first group cannot have a line feed inserted,
       the next one can, etc.
    """
    result = []
    text = []
    line = iter(line)
    while True:
        # First build and yield an unsplittable group
        for item in line:
            text.append(item)
            if item in _BEGIN_DELIM:
                break
        if len(text) <= 0:
            break
        result.append(text)

        # Now build and yield a splittable group
        level = 0
        text = []
        for item in line:
            if item in _BEGIN_DELIM:
                level += 1
            elif item in _END_DELIM:
                level -= 1
                if level < 0:
                    result.append(text)
                    text = [item]
                    break
            text.append(item)
        else:
            break
    return result


_STATEMENTS = frozenset(['del ', 'return', 'yield ', 'if ', 'while '])


def add_parens(line: list, maxline: int, indent: int) -> list:
    """Attempt to add parentheses around the line
       in order to make it splittable.
    """

    if line[0] in _STATEMENTS:
        index = 1
        if not line[0].endswith(' '):
            index = 2
            assert line[1] == ' '
        line.insert(index, '(')
        if line[-1] == ':':
            line.insert(-1, ')')
        else:
            line.append(')')

    # That was the easy stuff.  Now for assignments.
    groups = get_assign_groups(line)
    if len(groups) == 1:
        # So sad, too bad
        return line

    counts = [total_length(x) for x in groups]
    didwrap = False

    # If the LHS is large, wrap it first
    if sum(counts[:-1]) >= (maxline - indent - 4):
        for group in groups[:-1]:
            didwrap = False  # Only want to know about last group
            if len(group) > 1:
                group.insert(0, '(')
                group.insert(-1, ')')
                didwrap = True

    # Might not need to wrap the RHS if wrapped the LHS
    if (not didwrap) or (counts[-1] > (maxline - indent - 10)):
        groups[-1].insert(0, '(')
        groups[-1].append(')')

    return [item for group in groups for item in group]


# Assignment operators
_OPS = list('|^&+-*/%@~') + '<< >> // **'.split() + ['']
_OPS = frozenset(' %s= ' % x for x in _OPS)


def get_assign_groups(line: list) -> list:
    """ Split a line into groups by assignment (including
        augmented assignment)
    """
    result = []
    group = []
    for item in line:
        group.append(item)
        if item in _OPS:
            result.append(group)
            group = []
    result.append(group)
    return result


def _properly_indented(s, line_indent):
    mylist = s.split('\n')[1:]
    mylist = [x.rstrip() for x in mylist]
    mylist = [x for x in mylist if x]
    if not s:
        return False
    counts = [(len(x) - len(x.lstrip())) for x in mylist]
    return counts and min(counts) >= line_indent


_MYSPLIT = re.compile(r'(\\|\"\"\"|\"$)').split
_REPLACEMENTS = {'\\': '\\\\', '"""': '""\\"', '"': '\\"'}


def _prep_triple_quotes(s: str) -> str:
    """ Split the string up and force-feed some replacements
        to make sure it will round-trip OK
    """

    s = _MYSPLIT(s)
    s[1::2] = (_REPLACEMENTS[x] for x in s[1::2])
    return ''.join(s)


def string_triplequote_repr(s: str) -> str:
    """Return string's python representation in triple quotes.
    """
    return '"""%s"""' % _prep_triple_quotes(s)


def pretty_string(s, embedded, current_line, uni_lit=False,
                  min_trip_str=20, max_line=100):
    """There are a lot of reasons why we might not want to or
       be able to return a triple-quoted string.  We can always
       punt back to the default normal string.
    """

    default = repr(s)

    if not isinstance(s, str):
        # Punt on abnormal strings
        return default

    len_s = len(default)

    if current_line.strip():
        len_current = len(current_line)
        second_line_start = s.find('\n') + 1
        if embedded > 1 and not second_line_start:
            return default

        if len_s < min_trip_str:
            return default

        line_indent = len_current - len(current_line.lstrip())

        # Could be on a line by itself...
        if embedded and not second_line_start:
            return default

        total_len = len_current + len_s
        if total_len < max_line and not _properly_indented(s, line_indent):
            return default

    fancy = string_triplequote_repr(s)

    # Sometimes this doesn't work.  One reason is that
    # the AST has no understanding of whether \r\n was
    # entered that way in the string or was a cr/lf in the
    # file.  So we punt just so we can round-trip properly.

    try:
        if eval(fancy) == s and '\r' not in fancy:
            return fancy
    except Exception:
        pass
    return default


def to_source(node, indent_with=' ' * 4, add_line_information=False,
              source_generator_class=None):
    """This function can convert a node tree back into python sourcecode.
    This is useful for debugging purposes, especially if you're dealing with
    custom asts not generated by python itself.

    It could be that the sourcecode is evaluable when the AST itself is not
    compilable / evaluable.  The reason for this is that the AST contains some
    more data than regular sourcecode does, which is dropped during
    conversion.

    Each level of indentation is replaced with `indent_with`.  Per default this
    parameter is equal to four spaces as suggested by PEP 8, but it might be
    adjusted to match the application's styleguide.

    If `add_line_information` is set to `True` comments for the line numbers
    of the nodes are added to the output.  This can be used to spot wrong line
    number information of statement nodes.

    `source_generator_class` defaults to `SourceGenerator`, and specifies the
    class that will be instantiated and used to generate the source code.

    """
    if source_generator_class is None:
        source_generator_class = SourceGenerator
    elif not inspect.isclass(source_generator_class):
        raise TypeError('source_generator_class should be a class')
    elif not issubclass(source_generator_class, SourceGenerator):
        raise TypeError('source_generator_class should be a subclass of SourceGenerator')
    generator = source_generator_class(indent_with, add_line_information)
    generator.visit(node)
    generator.result.append('\n')
    if frozenset(generator.result[0]) == frozenset('\n'):
        generator.result[0] = ''
    return pretty_source(generator.result)


def set_precedence(value, *nodes):
    """Set the precedence of the children nodes to value.
    """
    if isinstance(value, ast.AST):
        value = get_op_precedence(value)
    for node in nodes:
        if isinstance(node, ast.AST):
            node._pp = value
        elif isinstance(node, list):
            set_precedence(value, *node)


class Delimit(object):
    """A context manager that can add enclosing
       delimiters around the output of a
       SourceGenerator method.  By default, the
       parentheses are added, but the enclosed code
       may set discard=True to get rid of them.
    """

    def __init__(self, *args):
        """ use write instead of using result directly
            for initial data, because it may flush
            preceding data into result.
        """
        self.discard = False
        tree = None
        delimiters = '()'
        node = None
        op = None
        for arg in args:
            if isinstance(arg, SourceGenerator):
                tree = arg
            elif isinstance(arg, ast.AST):
                if node is None:
                    node = arg
                else:
                    op = arg
            elif isinstance(arg, str) and (len(arg) >= 2):
                delimiters = arg

        if tree is None:
            raise ValueError('Missing SourceGenerator instance.')


        tree.write(delimiters[0])
        self.result = tree.result
        self.start = len(self.result) - 1
        self.closing = delimiters[1]
        if node is not None:
            self.p = p = get_op_precedence(op or node)
            self.pp = pp = tree.get__pp(node)
            self.discard = p >= pp

    def __enter__(self):
        return self

    def __exit__(self, *exc_info):
        if self.discard:
            # Can't pop() because the index change would throw off colinfo
            self.result[self.start] = ''
        else:
            self.result.append(self.closing)


def node_to_list(node, default_name='', unknown=None):
    """Return an object converted to a list:

       - If the object has a _fields attribute,
         it gets attributes in the order of this
         and returns name, value pairs.

       - Otherwise, if the object is a list instance,
         it returns name, value pairs for each item
         in the list, where the name is passed into
         this function (defaults to blank).

       - Can update an unknown set with information about
         attributes that do not exist in fields.
    """
    result = []
    fields = getattr(node, '_fields', None)
    if fields is not None:
        for name in fields:
            value = getattr(node, name, None)
            if value is not None:
                result.append((value, name))
        if unknown is not None:
            unknown.update(frozenset(vars(node)) - frozenset(fields))
    elif isinstance(node, list):
        for value in node:
            result.append((value, default_name))
    return result


def dump_tree(node: ast.AST, name: str = None, initial_indent: str = '',
              indentation: str = '    ',
              maxline: int = 120, maxmerged: int = 80) -> str:
    """Dumps an AST or similar structure:

       - Pretty-prints with indentation
       - Doesn't print line/column/ctx info

    """
    level = initial_indent + indentation
    name = name and name + '=' or ''
    values = node_to_list(node)
    if isinstance(node, list):
        prefix, suffix = '%s[' % name, ']'
    elif len(values) > 0:
        prefix, suffix = '%s%s(' % (name, type(node).__name__), ')'
    elif isinstance(node, ast.AST):
        prefix, suffix = name + type(node).__name__, ''
    else:
        return '%s%s' % (name, repr(node))
    node = [dump_tree(a, b, level) for a, b in values if b != 'ctx']
    oneline = '%s%s%s' % (prefix, ', '.join(node), suffix)
    if (len(oneline) + len(initial_indent)) < maxline:
        return '%s' % oneline
    if (len(node) > 0) and ((len(prefix) + len(node[0])) < maxmerged):
        prefix = '%s%s,' % (prefix, node.pop(0))
    node = (',\n%s' % level).join(node).lstrip()
    return '%s\n%s%s%s' % (prefix, level, node, suffix)


class ExplicitNodeVisitor(ast.NodeVisitor):
    """This expands on the ast module's NodeVisitor class
    to remove any implicit visits.

    """

    @staticmethod
    def abort_visit(node):
        raise AttributeError('No defined handler for node of type ' +
                             node.__class__.__name__)

    def visit(self, node):
        """Visit a node."""
        method = 'visit_' + node.__class__.__name__
        visitor = getattr(self, method, self.abort_visit)
        return visitor(node)

class SourceGenerator(ExplicitNodeVisitor):
    """This visitor is able to transform a well formed syntax tree into Python
    sourcecode.

    For more details have a look at the docstring of the `to_source`
    function.

    """

    @staticmethod
    def get_op_symbol(obj: ast.AST, fmt: str = '%s') -> str:
        """Given an AST node object, returns a string containing the symbol.
        """
        return fmt % _SYMBOL_DATA.get(type(obj), '')

    using_unicode_literals = False

    def __init__(self, indent_with=' ' * 4, add_line_information=False):
        self.result = []
        self.indent_with = indent_with
        self.add_line_information = add_line_information
        self.indentation = 0  # Current indentation level
        self.new_lines = 0  # Number of lines to insert before next code
        self.colinfo = 0, 0  # index in result of string containing linefeed, and
                             # position of last linefeed in that string

        self.discard_numeric_delim_for_const = False

    def write(self, *params):
        for item in params:
            if isinstance(item, ast.AST):
                self.visit(item)
            elif callable(item):
                item()
            else:
                if self.new_lines > 0:
                    self.result.append('\n' * self.new_lines)
                    self.colinfo = len(self.result), 0
                    self.result.append(self.indent_with * self.indentation)
                    self.new_lines = 0
                if item:
                    self.result.append(item)

    def __getattr__(self, name, defaults=dict(keywords=(),
                    _pp=_MAX_PRECEDENCE).get):
        """ Get an attribute of the node.
            like dict.get (returns None if doesn't exist)
        """
        if not name.startswith('get_'):
            raise AttributeError
        geta = getattr
        shortname = name[4:]
        default = defaults(shortname)

        def getter(node):
            return geta(node, shortname, default)

        setattr(self, name, getter)
        return getter

    def delimit(self, *args):
        return Delimit(self, *args)

    def conditional_write(self, *stuff):
        if stuff[-1] is not None:
            self.write(*stuff)
            # Inform the caller that we wrote
            return True
        return False

    def newline(self, node=None, extra=0):
        self.new_lines = max(self.new_lines, 1 + extra)
        if node is not None and self.add_line_information:
            self.write('# line: %s' % node.lineno)
            self.new_lines = 1

    def body(self, statements):
        self.indentation += 1
        self.write(*statements)
        self.indentation -= 1

    def else_body(self, elsewhat):
        if elsewhat:
            self.write(self.newline, 'else:')
            self.body(elsewhat)

    def visit_arguments(self, node):
        want_comma = []

        def write_comma():
            if want_comma:
                self.write(', ')
            else:
                want_comma.append(True)

        def loop_args(args, defaults):
            set_precedence(_PRECEDENCE.Comma, defaults)
            padding = [None] * (len(args) - len(defaults))
            for arg, default in zip(args, padding + defaults):
                self.write(write_comma, arg)
                self.conditional_write('=', default)

        posonlyargs = getattr(node, 'posonlyargs', [])
        offset = 0
        if posonlyargs:
            offset += len(node.defaults) - len(node.args)
            loop_args(posonlyargs, node.defaults[:offset])
            self.write(write_comma, '/')

        loop_args(node.args, node.defaults[offset:])
        self.conditional_write(write_comma, '*', node.vararg)

        kwonlyargs = self.get_kwonlyargs(node)
        if kwonlyargs:
            if node.vararg is None:
                self.write(write_comma, '*')
            loop_args(kwonlyargs, node.kw_defaults)
        self.conditional_write(write_comma, '**', node.kwarg)

    def statement(self, node, *params, **kw):
        self.newline(node)
        self.write(*params)

    def decorators(self, node, extra):
        self.newline(extra=extra)
        for decorator in node.decorator_list:
            self.statement(decorator, '@', decorator)

    def comma_list(self, items, trailing=False):
        set_precedence(_PRECEDENCE.Comma, *items)
        for idx, item in enumerate(items):
            self.write(', ' if idx else '', item)
        self.write(',' if trailing else '')

    def type_params(self, node):
        if getattr(node, 'type_params', []):  # Python >= 3.12
            self.write('[')
            self.comma_list(node.type_params)
            self.write(']')

    # Statements

    def visit_Assign(self, node):
        set_precedence(node, node.value, *node.targets)
        self.newline(node)
        for target in node.targets:
            self.write(target, ' = ')
        self.visit(node.value)

    def visit_AugAssign(self, node):
        set_precedence(node, node.value, node.target)
        self.statement(node, node.target, self.get_op_symbol(node.op, ' %s= '),
                       node.value)

    def visit_AnnAssign(self, node):
        set_precedence(node, node.target, node.annotation)
        set_precedence(_PRECEDENCE.Comma, node.value)
        need_parens = isinstance(node.target, ast.Name) and not node.simple
        begin = '(' if need_parens else ''
        end = ')' if need_parens else ''
        self.statement(node, begin, node.target, end, ': ', node.annotation)
        self.conditional_write(' = ', node.value)

    def visit_ImportFrom(self, node):
        self.statement(node, 'from ', node.level * '.',
                       node.module or '', ' import ')
        self.comma_list(node.names)
        # Goofy stuff for Python 2.7 _pyio module
        if node.module == '__future__' and 'unicode_literals' in (
                x.name for x in node.names):
            self.using_unicode_literals = True

    def visit_Import(self, node):
        self.statement(node, 'import ')
        self.comma_list(node.names)

    def visit_Expr(self, node):
        set_precedence(node, node.value)
        self.statement(node)
        self.generic_visit(node)

    def visit_TypeAlias(self, node):
        self.statement(node, 'type ', node.name)
        self.type_params(node)
        self.write(' = ')
        self.visit(node.value)

    def visit_TypeVar(self, node):
        self.write(node.name)
        if node.bound:
            self.write(': ', node.bound)

    def visit_TypeVarTuple(self, node):
        self.write('*')
        self.write(node.name)

    def visit_ParamSpec(self, node):
        self.write('**')
        self.write(node.name)

    def visit_FunctionDef(self, node, is_async=False):
        prefix = 'async ' if is_async else ''
        self.decorators(node, 1 if self.indentation else 2)
        self.statement(node, '%sdef %s' % (prefix, node.name))
        self.type_params(node)
        self.write('(')
        self.visit_arguments(node.args)
        self.write(')')
        self.conditional_write(' -> ', self.get_returns(node))
        self.write(':')
        self.body(node.body)
        if not self.indentation:
            self.newline(extra=2)

    # introduced in Python 3.5
    def visit_AsyncFunctionDef(self, node):
        self.visit_FunctionDef(node, is_async=True)

    def visit_ClassDef(self, node):
        have_args = []

        def paren_or_comma():
            if have_args:
                self.write(', ')
            else:
                have_args.append(True)
                self.write('(')

        self.decorators(node, 2)
        self.statement(node, 'class %s' % node.name)
        self.type_params(node)
        for base in node.bases:
            self.write(paren_or_comma, base)
        # keywords not available in early version
        for keyword in self.get_keywords(node):
            self.write(paren_or_comma, keyword.arg or '',
                       '=' if keyword.arg else '**', keyword.value)
        self.conditional_write(paren_or_comma, '*', self.get_starargs(node))
        self.conditional_write(paren_or_comma, '**', self.get_kwargs(node))
        self.write(have_args and '):' or ':')
        self.body(node.body)
        if not self.indentation:
            self.newline(extra=2)

    def visit_If(self, node):
        set_precedence(node, node.test)
        self.statement(node, 'if ', node.test, ':')
        self.body(node.body)
        while True:
            else_ = node.orelse
            if len(else_) == 1 and isinstance(else_[0], ast.If):
                node = else_[0]
                set_precedence(node, node.test)
                self.write(self.newline, 'elif ', node.test, ':')
                self.body(node.body)
            else:
                self.else_body(else_)
                break

    def visit_For(self, node, is_async=False):
        set_precedence(node, node.target)
        prefix = 'async ' if is_async else ''
        self.statement(node, '%sfor ' % prefix,
                       node.target, ' in ', node.iter, ':')
        self.body(node.body)
        self.else_body(node.orelse)

    # introduced in Python 3.5
    def visit_AsyncFor(self, node):
        self.visit_For(node, is_async=True)

    def visit_While(self, node):
        set_precedence(node, node.test)
        self.statement(node, 'while ', node.test, ':')
        self.body(node.body)
        self.else_body(node.orelse)

    def visit_With(self, node, is_async=False):
        prefix = 'async ' if is_async else ''
        self.statement(node, '%swith ' % prefix)
        if hasattr(node, "context_expr"):  # Python < 3.3
            self.visit_withitem(node)
        else:                              # Python >= 3.3
            self.comma_list(node.items)
        self.write(':')
        self.body(node.body)

    # new for Python 3.5
    def visit_AsyncWith(self, node):
        self.visit_With(node, is_async=True)

    # new for Python 3.3
    def visit_withitem(self, node):
        self.write(node.context_expr)
        self.conditional_write(' as ', node.optional_vars)

    # deprecated in Python 3.8
    def visit_NameConstant(self, node):
        self.write(repr(node.value))

    def visit_Pass(self, node):
        self.statement(node, 'pass')

    def visit_Print(self, node):
        # XXX: python 2.6 only
        self.statement(node, 'print ')
        values = node.values
        if node.dest is not None:
            self.write(' >> ')
            values = [node.dest] + node.values
        self.comma_list(values, not node.nl)

    def visit_Delete(self, node):
        self.statement(node, 'del ')
        self.comma_list(node.targets)

    def visit_TryExcept(self, node):
        self.statement(node, 'try:')
        self.body(node.body)
        self.write(*node.handlers)
        self.else_body(node.orelse)

    # new for Python 3.3
    def visit_Try(self, node):
        self.statement(node, 'try:')
        self.body(node.body)
        self.write(*node.handlers)
        self.else_body(node.orelse)
        if node.finalbody:
            self.statement(node, 'finally:')
            self.body(node.finalbody)

    def visit_ExceptHandler(self, node):
        self.statement(node, 'except')
        if self.conditional_write(' ', node.type):
            self.conditional_write(' as ', node.name)
        self.write(':')
        self.body(node.body)

    def visit_TryFinally(self, node):
        self.statement(node, 'try:')
        self.body(node.body)
        self.statement(node, 'finally:')
        self.body(node.finalbody)

    def visit_Exec(self, node):
        dicts = node.globals, node.locals
        dicts = dicts[::-1] if dicts[0] is None else dicts
        self.statement(node, 'exec ', node.body)
        self.conditional_write(' in ', dicts[0])
        self.conditional_write(', ', dicts[1])

    def visit_Assert(self, node):
        set_precedence(node, node.test, node.msg)
        self.statement(node, 'assert ', node.test)
        self.conditional_write(', ', node.msg)

    def visit_Global(self, node):
        self.statement(node, 'global ', ', '.join(node.names))

    def visit_Nonlocal(self, node):
        self.statement(node, 'nonlocal ', ', '.join(node.names))

    def visit_Return(self, node):
        set_precedence(node, node.value)
        self.statement(node, 'return')
        self.conditional_write(' ', node.value)

    def visit_Break(self, node):
        self.statement(node, 'break')

    def visit_Continue(self, node):
        self.statement(node, 'continue')

    def visit_Raise(self, node):
        # XXX: Python 2.6 / 3.0 compatibility
        self.statement(node, 'raise')
        if self.conditional_write(' ', self.get_exc(node)):
            self.conditional_write(' from ', node.cause)
        elif self.conditional_write(' ', self.get_type(node)):
            set_precedence(node, node.inst)
            self.conditional_write(', ', node.inst)
            self.conditional_write(', ', node.tback)

    # Match statement (introduced in Python 3.10)
    def visit_Match(self, node):
        self.discard_numeric_delim_for_const = True
        self.statement(node, 'match ', node.subject, ':')
        self.body(node.cases)
        self.discard_numeric_delim_for_const = False

    def visit_match_case(self, node):
        self.statement(node, 'case ', node.pattern)
        self.conditional_write(' if ', node.guard)
        self.write(':')
        self.body(node.body)

    def visit_MatchSequence(self, node):
        with self.delimit('[]'):
            self.comma_list(node.patterns)

    def visit_MatchValue(self, node):
        self.write(node.value)

    def visit_MatchSingleton(self, node):
        self.write(str(node.value))

    def visit_MatchStar(self, node):
        self.write('*', node.name or '_')

    def visit_MatchMapping(self, node):
        with self.delimit('{}'):
            for idx, (key, value) in enumerate(zip(node.keys, node.patterns)):
                if key:
                    set_precedence(_PRECEDENCE.Comma, value)
                self.write(', ' if idx else '',
                           key if key else '',
                           ': ' if key else '**', value)
            if node.rest:
                if node.keys:
                    self.write(', ')
                self.write('**', node.rest)

    def visit_MatchAs(self, node):
        if not node.pattern:
            self.write(node.name or '_')
        else:
            self.write(node.pattern, ' as ', node.name)

    def visit_MatchOr(self, node):
        for idx, pattern in enumerate(node.patterns):
            self.write(' | ' if idx else '', pattern)

    def visit_MatchClass(self, node):
        write = self.write
        want_comma = []

        def write_comma():
            if want_comma:
                write(', ')
            else:
                want_comma.append(True)

        self.visit(node.cls)
        with self.delimit('()'):
            args = node.patterns
            for arg in args:
                write(write_comma, arg)

            kwd_attrs = node.kwd_attrs
            kwd_patterns = node.kwd_patterns

            for key, value in zip(kwd_attrs, kwd_patterns):
                write(write_comma, key, '=', value)

    # Expressions

    def visit_Attribute(self, node):
        self.write(node.value, '.', node.attr)

    def visit_Call(self, node):
        write = self.write
        want_comma = []

        def write_comma():
            if want_comma:
                write(', ')
            else:
                want_comma.append(True)

        args = node.args
        keywords = node.keywords
        starargs = self.get_starargs(node)
        kwargs = self.get_kwargs(node)
        numargs = len(args) + len(keywords)
        numargs += starargs is not None
        numargs += kwargs is not None
        p = _PRECEDENCE.Comma if numargs > 1 else _PRECEDENCE.call_one_arg
        set_precedence(p, *args)
        self.visit(node.func)
        write('(')
        for arg in args:
            write(write_comma, arg)

        set_precedence(_PRECEDENCE.Comma,
            *(x.value for x in keywords if x.arg))
        for keyword in keywords:
            # a keyword.arg of None indicates dictionary unpacking
            # (Python >= 3.5)
            arg = keyword.arg or ''
            write(write_comma, arg, '=' if arg else '**', keyword.value)
        # 3.5 no longer has these
        self.conditional_write(write_comma, '*', starargs)
        self.conditional_write(write_comma, '**', kwargs)
        write(')')

    def visit_Name(self, node):
        self.write(node.id)

    # ast.Constant is new in Python 3.6 and it replaces ast.Bytes,
    # ast.Ellipsis, ast.NameConstant, ast.Num, ast.Str in Python 3.8
    def visit_Constant(self, node):
        value = node.value

        if isinstance(value, (int, float, complex)):
            with self.delimit(node) as delimiters:
                if self.discard_numeric_delim_for_const:
                    delimiters.discard = True
                self._handle_numeric_constant(value)
        elif isinstance(value, str):
            self._handle_string_constant(node, node.value)
        elif value is Ellipsis:
            self.write('...')
        else:
            self.write(repr(value))

    def visit_JoinedStr(self, node):
        self._handle_string_constant(node, None, is_joined=True)

    def _handle_string_constant(self, node, value, is_joined=False):
        # embedded is used to control when we might want
        # to use a triple-quoted string.  We determine
        # if we are in an assignment and/or in an expression
        precedence = self.get__pp(node)
        embedded = ((precedence > _PRECEDENCE.Expr) +
                    (precedence >= _PRECEDENCE.Assign))

        # Flush any pending newlines, because we're about
        # to severely abuse the result list.
        self.write('')
        result = self.result

        # Calculate the string representing the line
        # we are working on, up to but not including
        # the string we are adding.

        res_index, str_index = self.colinfo
        current_line = self.result[res_index:]
        if str_index:
            current_line[0] = current_line[0][str_index:]
        current_line = ''.join(current_line)

        has_ast_constant = sys.version_info >= (3, 6)

        if is_joined:
            # Handle new f-strings.  This is a bit complicated, because
            # the tree can contain subnodes that recurse back to JoinedStr
            # subnodes...

            def recurse(node):
                for value in node.values:
                    if isinstance(value, ast.Str):
                        # Double up braces to escape them.
                        self.write(value.s.replace('{', '{{').replace('}', '}}'))
                    elif isinstance(value, ast.FormattedValue):
                        with self.delimit('{}'):
                            set_precedence(value, value.value)
                            self.visit(value.value)
                            if value.conversion != -1:
                                self.write('!%s' % chr(value.conversion))
                            if value.format_spec is not None:
                                self.write(':')
                                recurse(value.format_spec)
                    elif has_ast_constant and isinstance(value, ast.Constant):
                        self.write(value.value)
                    else:
                        kind = type(value).__name__
                        assert False, 'Invalid node %s inside JoinedStr' % kind

            index = len(result)
            recurse(node)

            # Flush trailing newlines (so that they are part of mystr)
            self.write('')
            mystr = ''.join(result[index:])
            del result[index:]
            self.colinfo = res_index, str_index  # Put it back like we found it
            uni_lit = False  # No formatted byte strings

        else:
            assert value is not None, "Node value cannot be None"
            mystr = value
            uni_lit = self.using_unicode_literals

        mystr = pretty_string(mystr, embedded, current_line, uni_lit)

        if is_joined:
            mystr = 'f' + mystr
        elif getattr(node, 'kind', False):
            # Constant.kind is a Python 3.8 addition.
            mystr = node.kind + mystr

        self.write(mystr)

        lf = mystr.rfind('\n') + 1
        if lf:
            self.colinfo = len(result) - 1, lf

    # deprecated in Python 3.8
    def visit_Str(self, node):
        self._handle_string_constant(node, node.s)

    # deprecated in Python 3.8
    def visit_Bytes(self, node):
        self.write(repr(node.s))

    def _handle_numeric_constant(self, value):
        x = value

        def part(p, imaginary):
            # Represent infinity as 1e1000 and NaN as 1e1000-1e1000.
            s = 'j' if imaginary else ''
            try:
                if math.isinf(p):
                    if p < 0:
                        return '-1e1000' + s
                    return '1e1000' + s
                if math.isnan(p):
                    return '(1e1000%s-1e1000%s)' % (s, s)
            except OverflowError:
                # math.isinf will raise this when given an integer
                # that's too large to convert to a float.
                pass
            return repr(p) + s

        real = part(x.real if isinstance(x, complex) else x, imaginary=False)
        if isinstance(x, complex):
            imag = part(x.imag, imaginary=True)
            if x.real == 0:
                s = imag
            elif x.imag == 0:
                s = '(%s+0j)' % real
            else:
                # x has nonzero real and imaginary parts.
                s = '(%s%s%s)' % (real, ['+', ''][imag.startswith('-')], imag)
        else:
            s = real
        self.write(s)

    def visit_Num(self, node,
                  # constants
                  new=sys.version_info >= (3, 0)):
        with self.delimit(node) as delimiters:
            self._handle_numeric_constant(node.n)

            # We can leave the delimiters handling in visit_Num
            # since this is meant to handle a Python 2.x specific
            # issue and ast.Constant exists only in 3.6+

            # The Python 2.x compiler merges a unary minus
            # with a number.  This is a premature optimization
            # that we deal with here...
            if not new and delimiters.discard:
                if not isinstance(node.n, complex) and node.n < 0:
                    pow_lhs = _PRECEDENCE.Pow + 1
                    delimiters.discard = delimiters.pp != pow_lhs
                else:
                    op = self.get__p_op(node)
                    delimiters.discard = not isinstance(op, ast.USub)

    def visit_Tuple(self, node):
        with self.delimit(node) as delimiters:
            # Two things are special about tuples:
            #   1) We cannot discard the enclosing parentheses if empty
            #   2) We need the trailing comma if only one item
            elts = node.elts
            delimiters.discard = delimiters.discard and elts
            self.comma_list(elts, len(elts) == 1)

    def visit_List(self, node):
        with self.delimit('[]'):
            self.comma_list(node.elts)

    def visit_Set(self, node):
        if node.elts:
            with self.delimit('{}'):
                self.comma_list(node.elts)
        else:
            # If we tried to use "{}" to represent an empty set, it would be
            # interpreted as an empty dictionary. We can't use "set()" either
            # because the name "set" might be rebound.
            self.write('{1}.__class__()')

    def visit_Dict(self, node):
        with self.delimit('{}'):
            for idx, (key, value) in enumerate(zip(node.keys, node.values)):
                if key:
                    set_precedence(_PRECEDENCE.Comma, value)
                self.write(', ' if idx else '',
                           key if key else '',
                           ': ' if key else '**', value)

    def visit_BinOp(self, node):
        op, left, right = node.op, node.left, node.right
        with self.delimit(node, op) as delimiters:
            ispow = isinstance(op, ast.Pow)
            p = delimiters.p
            set_precedence((_PRECEDENCE.Pow + 1) if ispow else p, left)
            set_precedence(_PRECEDENCE.PowRHS if ispow else (p + 1), right)
            self.write(left, self.get_op_symbol(op, ' %s '), right)

    def visit_BoolOp(self, node):
        with self.delimit(node, node.op) as delimiters:
            op = self.get_op_symbol(node.op, ' %s ')
            set_precedence(delimiters.p + 1, *node.values)
            for idx, value in enumerate(node.values):
                self.write(idx and op or '', value)

    def visit_Compare(self, node):
        with self.delimit(node, node.ops[0]) as delimiters:
            if self.discard_numeric_delim_for_const:
                delimiters.discard = True
            set_precedence(delimiters.p + 1, node.left, *node.comparators)
            self.visit(node.left)
            for op, right in zip(node.ops, node.comparators):
                self.write(self.get_op_symbol(op, ' %s '), right)

    # assignment expressions; new for Python 3.8
    def visit_NamedExpr(self, node):
        with self.delimit(node) as delimiters:
            p = delimiters.p
            set_precedence(p, node.target)
            set_precedence(p + 1, node.value)
            # Python is picky about delimiters for assignment
            # expressions: it requires at least one pair in any
            # statement that uses an assignment expression, even
            # when not necessary according to the precedence
            # rules. We address this with the kludge of forcing a
            # pair of parentheses around every assignment
            # expression.
            delimiters.discard = False
            self.write(node.target, ' := ', node.value)

    def visit_UnaryOp(self, node):
        with self.delimit(node, node.op) as delimiters:
            set_precedence(delimiters.p, node.operand)
            # In Python 2.x, a unary negative of a literal
            # number is merged into the number itself.  This
            # bit of ugliness means it is useful to know
            # what the parent operation was...
            node.operand._p_op = node.op
            sym = self.get_op_symbol(node.op)
            self.write(sym, ' ' if sym.isalpha() else '', node.operand)

    def visit_Subscript(self, node):
        set_precedence(node, node.slice)
        self.write(node.value, '[', node.slice, ']')

    def visit_Slice(self, node):
        set_precedence(node, node.lower, node.upper, node.step)
        self.conditional_write(node.lower)
        self.write(':')
        self.conditional_write(node.upper)
        if node.step is not None:
            self.write(':')
            if not (isinstance(node.step, ast.Name) and
                    node.step.id == 'None'):
                self.visit(node.step)

    def visit_Index(self, node):
        with self.delimit(node) as delimiters:
            set_precedence(delimiters.p, node.value)
            self.visit(node.value)

    def visit_ExtSlice(self, node):
        dims = node.dims
        set_precedence(node, *dims)
        self.comma_list(dims, len(dims) == 1)

    def visit_Yield(self, node):
        with self.delimit(node):
            set_precedence(get_op_precedence(node) + 1, node.value)
            self.write('yield')
            self.conditional_write(' ', node.value)

    # new for Python 3.3
    def visit_YieldFrom(self, node):
        with self.delimit(node):
            self.write('yield from ', node.value)

    # new for Python 3.5
    def visit_Await(self, node):
        with self.delimit(node):
            self.write('await ', node.value)

    def visit_Lambda(self, node):
        with self.delimit(node) as delimiters:
            set_precedence(delimiters.p, node.body)
            self.write('lambda ')
            self.visit_arguments(node.args)
            self.write(': ', node.body)

    def visit_Ellipsis(self, node):
        self.write('...')

    def visit_ListComp(self, node):
        with self.delimit('[]'):
            self.write(node.elt, *node.generators)

    def visit_GeneratorExp(self, node):
        with self.delimit(node) as delimiters:
            if delimiters.pp == _PRECEDENCE.call_one_arg:
                delimiters.discard = True
            set_precedence(_PRECEDENCE.Comma, node.elt)
            self.write(node.elt, *node.generators)

    def visit_SetComp(self, node):
        with self.delimit('{}'):
            self.write(node.elt, *node.generators)

    def visit_DictComp(self, node):
        with self.delimit('{}'):
            self.write(node.key, ': ', node.value, *node.generators)

    def visit_IfExp(self, node):
        with self.delimit(node) as delimiters:
            set_precedence(delimiters.p + 1, node.body, node.test)
            set_precedence(delimiters.p, node.orelse)
            self.write(node.body, ' if ', node.test, ' else ', node.orelse)

    def visit_Starred(self, node):
        self.write('*', node.value)

    def visit_Repr(self, node):
        # XXX: python 2.6 only
        with self.delimit('``'):
            self.visit(node.value)

    def visit_Module(self, node):
        self.write(*node.body)

    visit_Interactive = visit_Module

    def visit_Expression(self, node):
        self.visit(node.body)

    # Helper Nodes

    def visit_arg(self, node):
        self.write(node.arg)
        self.conditional_write(': ', node.annotation)

    def visit_alias(self, node):
        self.write(node.name)
        self.conditional_write(' as ', node.asname)

    def visit_comprehension(self, node):
        set_precedence(node, node.iter, *node.ifs)
        set_precedence(_PRECEDENCE.comprehension_target, node.target)
        stmt = ' async for ' if self.get_is_async(node) else ' for '
        self.write(stmt, node.target, ' in ', node.iter)
        for if_ in node.ifs:
            self.write(' if ', if_)

class JavaScriptGenerator(SourceGenerator):
    """This visitor outputs JavaScript from a well formed syntax tree."""

    BUILTIN_REPLACEMENT_MAP = {
        'abs': 'Math.abs',
        'all': '.every((e) => Boolean(e))',
        'any': '.some((e) => Boolean(e))',
        'ascii': '.toString()',
        'bool': 'Boolean',
        'chr': 'String.fromCharCode',
        'dict': 'new Map',
        'dir': 'console.dir',
        'frozenset': 'new Set',
        'input': 'prompt',
        'len': '.length',
        'list': 'new Array',
        'max': 'Math.max',
        'min': 'Math.min',
        'ord': '.charCodeAt()',
        'pow': 'Math.pow',
        'print': 'console.log',
        'repr': '.toString()',
        'reversed': '.slice().reverse()',
        'round': 'Math.round',
        'set': 'new Set',
        'sum': '.reduce((accumulator, currentValue) => accumulator + currentValue, 0)',
        'tuple': 'new Array',
        # Special attributes - take care they do not trip you up!
        '__init__': 'constructor',
        '__repr__': 'toString',
        '__str__': 'toString'
    }
    """Dictionary mapping Python built-ins to JavaScript equivalents."""

    SEMICOLON = ';'
    """String semicolon to terminate a statement in JavaScript."""

    THIS = 'self'
    """String Python convention to replace in JavaScript."""

    @staticmethod
    def get_op_symbol(obj: ast.AST, fmt: str = '%s') -> str:
        """Given an AST node object, returns a string containing the symbol.

        The code is modified from the parent class to return the JavaScript
        symbol. An implementation decision was made to map Python equality to
        JavaScript strict equality.
        """
        if isinstance(obj, ast.Or):
            return fmt % '||'
        if isinstance(obj, ast.And):
            return fmt % '&&'
        if isinstance(obj, ast.Not):
            return fmt % '!'
        if isinstance(obj, ast.Eq):
            return fmt % '==='
        if isinstance(obj, ast.NotEq):
            return fmt % '!=='
        if isinstance(obj, ast.Is):
            return fmt % '=='
        if isinstance(obj, ast.IsNot):
            return fmt % '!='
        return SourceGenerator.get_op_symbol(obj, fmt)

    @staticmethod
    def _get_range_arguments(node):
        """Return start, stop, and step arguments from a range() call."""
        result = []
        if (isinstance(node, ast.Call) and
            isinstance(node.func, ast.Name) and
            (node.func.id == 'range')):
            # Only parse arguments for range() call
            # Make a shallow copy of the arguments to avoid changing the node
            result = list(node.args)[:3]
            if len(result) == 1:
                # If there is one argument, then that is stop
                # start defaults to 0
                result.insert(0, ast.Constant(value=0))
            if len(result) == 2:
                # If there are two arguments, then they are start and stop
                # step defaults to 1
                result.append(ast.Constant(value=1))
        return result

    @staticmethod
    def _get_variables(node, variable_counter):
        """Return a list of all assignment target names under node."""
        result = []
        if isinstance(node, ast.AST):
            for n in ast.walk(node):
                if (isinstance(n, ast.Name) and
                    isinstance(n.ctx, ast.Store) and
                    (variable_counter.get(n.id, 0) > 1)):
                    result.append(n.id)
        return sorted(frozenset(result))

    @staticmethod
    def _is_generator(node):
        """Return True if node contains an ast.Yield child."""
        if isinstance(node, ast.AST):
            for n in ast.walk(node):
                if isinstance(n, ast.Yield):
                    return True
        return False

    def __init__(self, indent_with=' ' * 2, add_line_information=False):
        super().__init__(indent_with, add_line_information)

        self.in_class = False
        """Boolean flag indicating we are inside a class definition."""

        self.in_function = False
        """Boolean flag indicating we are inside a function definition."""

        self.first_visit = True
        """Boolean flag indicating if this is the initial visit."""

        self.class_names = set()
        """set of string names of defined classes."""

        self.variable_counter = collections.Counter()
        """Count the number of times each variable is assigned."""

    def visit(self, node):
        """Visit a node."""
        if self.first_visit:
            for n in ast.walk(node):
                if isinstance(n, ast.ClassDef):
                    self.class_names.add(n.name)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                    # Count variable assignments
                    # Looking for Name node with Store context
                    # includes the target of For loop!
                    self.variable_counter.update([n.id])
            self.first_visit = False

        super().visit(node)

    def else_body(self, elsewhat):
        if elsewhat:
            self.write(self.newline, 'else ', '{')
            self.body(elsewhat)
            self.newline()
            self.write('}')

    def visit_arguments(self, node):
        want_comma = False

        def write_comma():
            nonlocal want_comma
            if want_comma:
                self.write(', ')
            else:
                want_comma = True

        def loop_args(args, defaults):
            set_precedence(_PRECEDENCE.Comma, defaults)
            padding = [None] * (len(args) - len(defaults))
            for arg, default in zip(args, padding + defaults):
                self.write(write_comma, arg)
                self.conditional_write('=', default)

        # Make a shallow copy of the arguments to avoid changing the node
        node_args = list(node.args)
        if (self.in_class and (len(node_args) > 0) and
            (node_args[0].arg == JavaScriptGenerator.THIS)):
            # Drop the self argument in method declarations
            node_args.pop(0)

        posonlyargs = getattr(node, 'posonlyargs', [])
        offset = 0
        if posonlyargs:
            offset += len(node.defaults) - len(node_args)
            loop_args(posonlyargs, node.defaults[:offset])
            self.write(write_comma, '/')

        loop_args(node_args, node.defaults[offset:])
        self.conditional_write(write_comma, '*', node.vararg)

        kwonlyargs = self.get_kwonlyargs(node)
        if kwonlyargs:
            if node.vararg is None:
                self.write(write_comma, '*')
            loop_args(kwonlyargs, node.kw_defaults)
        self.conditional_write(write_comma, '**', node.kwarg)

    def write_docstring(self, node):
        """Write the docstring for node as a multi-line JavaScript comment.

        Return True if a docstring was found and written. False otherwise.
        """
        docstring = ast.get_docstring(node)
        if isinstance(docstring, str):
            self.newline()
            self.write('/*')
            self.newline()
            for line in docstring.splitlines():
                self.write(' *')
                cleaned = line.rstrip()
                if len(cleaned) > 0:
                    self.write(' ' + cleaned)
                self.newline()
            self.write(' */')
            self.newline()
            return True
        return False

    # Statements

    def visit_Assign(self, node):
        set_precedence(node, node.value, *node.targets)
        self.newline(node)
        is_first = True
        for target in node.targets:
            if (is_first and isinstance(target, ast.Name) and
                (self.variable_counter.get(target.id, 0) == 1)):
                # Declare one off variable as constant
                if self.in_class and (not self.in_function):
                    self.write('static ')
                else:
                    self.write('const ')
            is_first = False
            self.write(target, ' = ')
        self.visit(node.value)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_AugAssign(self, node):
        super().visit_AugAssign(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_AnnAssign(self, node):
        super().visit_AnnAssign(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_ImportFrom(self, node):
        self.visit_Import(node, ImportFrom=True)

    def visit_Import(self, node, ImportFrom=False):
        self.statement(node, 'import ', '{', ' ')
        self.comma_list(node.names)
        self.write(' ', '}')
        if ImportFrom:
            self.write(' from "', node.level * '.', node.module or '', '"')
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_Expr(self, node):
        super().visit_Expr(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_FunctionDef(self, node, is_async=False):
        prefix = 'async ' if is_async else ''
        declaration = 'function '
        name = node.name
        if self.in_class:
            if not self.in_function:
                # Drop "function" keyword for class methods
                declaration = ''
            if name.startswith('__'):
                if name in JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP:
                    name = JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP[name]
        else:
            if self._is_generator(node):
                declaration = 'function* '

        variable_list = self._get_variables(node, self.variable_counter)

        self.in_function = True

        self.decorators(node, 1 if self.indentation > 0 else 2)
        if self.write_docstring(node):
            # Drop the docstring in the body
            # if it is successfully written as a comment
            start = 1
        else:
            start = 0
        self.statement(node, '%s%s%s' % (prefix, declaration, name))
        self.type_params(node)
        self.write('(')
        self.visit_arguments(node.args)
        self.write(')')
        self.conditional_write(' -> ', self.get_returns(node))
        self.write(' ', '{')
        self.newline()

        self.indentation += 1
        if len(variable_list) > 0:
            # Hoist variables
            self.write('let ', ', '.join(variable_list))
            self.write(JavaScriptGenerator.SEMICOLON)
        self.write(*node.body[start:])
        self.indentation -= 1

        self.newline()
        self.write('}')
        if self.indentation <= 0:
            # Add 2 newlines if the function definition is at top level
            self.newline(extra=2)

        self.in_function = False

    def visit_ClassDef(self, node):
        have_args = False

        def paren_or_comma():
            nonlocal have_args
            if have_args:
                self.write(', ')
            else:
                have_args = True
                self.write(' extends ')

        self.in_class = True

        self.decorators(node, 2)
        if self.write_docstring(node):
            # Drop the docstring in the body
            # if it is successfully written as a comment
            start = 1
        else:
            start = 0
        self.statement(node, 'class %s' % node.name)
        self.type_params(node)
        for base in node.bases:
            self.write(paren_or_comma, base)
        # keywords not available in early version
        for keyword in self.get_keywords(node):
            self.write(paren_or_comma, keyword.arg or '',
                       '=' if keyword.arg else '**', keyword.value)
        self.conditional_write(paren_or_comma, '*', self.get_starargs(node))
        self.conditional_write(paren_or_comma, '**', self.get_kwargs(node))
        self.write(' ', '{')
        self.body(node.body[start:])
        self.newline()
        self.write('}')
        if self.indentation <= 0:
            self.newline(extra=2)

        self.in_class = False

    def visit_If(self, node):
        set_precedence(node, node.test)
        self.statement(node, 'if ', '(', node.test, ')', ' ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')
        while True:
            else_ = node.orelse
            if len(else_) == 1 and isinstance(else_[0], ast.If):
                node = else_[0]
                set_precedence(node, node.test)
                self.write(self.newline, 'else if ',
                           '(', node.test, ')', ' ', '{')
                self.body(node.body)
                self.newline()
                self.write('}')
            else:
                self.else_body(else_)
                break

    def visit_For(self, node, is_async=False):
        set_precedence(node, node.target)
        prefix = 'async ' if is_async else ''
        self.statement(node, '%sfor ' % prefix, '(', 'let ', node.target)

        range_arguments = self._get_range_arguments(node.iter)
        if len(range_arguments) == 3:
            # Translate looping over a range() call as indexed for loop
            self.discard_numeric_delim_for_const = True

            # Parse integer step amount, if possible
            step = 0
            is_decrement = False
            if isinstance(range_arguments[2], ast.Constant):
                step = range_arguments[2].value
                is_decrement = step < 0
            if isinstance(range_arguments[2], ast.UnaryOp):
                if isinstance(range_arguments[2].op, ast.USub):
                    is_decrement = True
                if isinstance(range_arguments[2].operand, ast.Constant):
                    step = -range_arguments[2].operand.value

            self.write(' = ', range_arguments[0], '; ')
            self.write(node.target, ' > ' if is_decrement else ' < ',
                       range_arguments[1], '; ', node.target)
            if abs(step) == 1:
                # Use decrement or increment operator when step is -1 or 1
                if is_decrement:
                    self.write('--')
                else:
                    self.write('++')
            else:
                # Otherwise, just add the step amount positive or negative
                self.write(' += ', range_arguments[2])

            self.discard_numeric_delim_for_const = False
        else:
            self.write(' of ', node.iter)

        self.write(')', ' ', '{')
        self.body(node.body)
        self.else_body(node.orelse)
        self.newline()
        self.write('}')

    def visit_While(self, node):
        set_precedence(node, node.test)
        self.statement(node, 'while ', '(', node.test, ')', ' ', '{')
        self.body(node.body)
        self.else_body(node.orelse)
        self.newline()
        self.write('}')

    def visit_With(self, node, is_async=False):
        prefix = 'async ' if is_async else ''
        self.statement(node, '%swith ' % prefix)
        with self.delimit():
            if hasattr(node, "context_expr"):  # Python < 3.3
                self.visit_withitem(node)
            else:                              # Python >= 3.3
                self.comma_list(node.items)
        self.write(' ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')

    def visit_Pass(self, node):
        pass

    def visit_Delete(self, node):
        self.statement(node, 'delete ')
        self.comma_list(node.targets)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_TryExcept(self, node):
        self.statement(node, 'try ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')
        self.write(*node.handlers)
        self.else_body(node.orelse)

    # new for Python 3.3
    def visit_Try(self, node):
        self.statement(node, 'try ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')
        self.write(*node.handlers)
        self.else_body(node.orelse)
        if node.finalbody:
            self.statement(node, 'finally ', '{')
            self.body(node.finalbody)
            self.newline()
            self.write('}')

    def visit_ExceptHandler(self, node):
        self.statement(node, 'catch ', '(')
        if self.conditional_write('', node.type):
            self.conditional_write(' as ', node.name)
        self.write(')', ' ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')

    def visit_TryFinally(self, node):
        self.statement(node, 'try ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')
        self.statement(node, 'finally ', '{')
        self.body(node.finalbody)
        self.newline()
        self.write('}')

    def visit_Exec(self, node):
        dicts = node.globals, node.locals
        dicts = dicts[::-1] if dicts[0] is None else dicts
        self.statement(node, 'eval', '(', node.body, ')')
        self.conditional_write(' in ', dicts[0])
        self.conditional_write(', ', dicts[1])

    def visit_Assert(self, node):
        set_precedence(node, node.test, node.msg)
        self.statement(node, 'console.assert', '(', node.test)
        self.conditional_write(', ', node.msg)
        self.write(')')
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_Return(self, node):
        super().visit_Return(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_Break(self, node):
        super().visit_Break(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_Continue(self, node):
        super().visit_Continue(node)
        self.write(JavaScriptGenerator.SEMICOLON)

    def visit_Raise(self, node):
        # XXX: Python 2.6 / 3.0 compatibility
        self.statement(node, 'throw')
        if self.conditional_write(' ', self.get_exc(node)):
            self.conditional_write(' from ', node.cause)
        elif self.conditional_write(' ', self.get_type(node)):
            set_precedence(node, node.inst)
            self.conditional_write(', ', node.inst)
            self.conditional_write(', ', node.tback)
        self.write(JavaScriptGenerator.SEMICOLON)

    # Match statement (introduced in Python 3.10)
    def visit_Match(self, node):
        self.discard_numeric_delim_for_const = True
        self.statement(node, 'switch ', '(', node.subject, ')', ' ', '{')
        self.body(node.cases)
        self.newline()
        self.write('}')
        self.discard_numeric_delim_for_const = False

    def visit_match_case(self, node):
        self.statement(node, 'case ', node.pattern)
        self.conditional_write(' if ', node.guard)
        self.write(': ', '{')
        self.body(node.body)
        self.newline()
        self.write('}')

    # Expressions

    def visit_Call(self, node):
        want_comma = False

        def write_comma():
            nonlocal want_comma
            if want_comma:
                self.write(', ')
            else:
                want_comma = True

        args = node.args
        keywords = node.keywords
        starargs = self.get_starargs(node)
        kwargs = self.get_kwargs(node)
        numargs = len(args) + len(keywords)
        numargs += starargs is not None
        numargs += kwargs is not None
        p = _PRECEDENCE.Comma if numargs > 1 else _PRECEDENCE.call_one_arg
        set_precedence(p, *args)

        replacement = None
        if isinstance(node.func, ast.Name):
            if node.func.id in self.class_names:
                # JavaScript objects must be created using "new" keyword
                self.write('new ')
            else:
                # Replace Python built-ins with JavaScript equivalents
                replacement = JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP.get(
                    node.func.id, None)
                if (isinstance(replacement, str) and
                    (not replacement.startswith('.'))):
                    self.write(replacement)
        if not isinstance(replacement, str):
            self.visit(node.func)
        self.write('(')
        for arg in args:
            self.write(write_comma, arg)

        set_precedence(_PRECEDENCE.Comma,
            *(x.value for x in keywords if x.arg))
        for keyword in keywords:
            # a keyword.arg of None indicates dictionary unpacking
            # (Python >= 3.5)
            arg = keyword.arg or ''
            self.write(write_comma, arg, '=' if arg else '**', keyword.value)
        # 3.5 no longer has these
        self.conditional_write(write_comma, '*', starargs)
        self.conditional_write(write_comma, '**', kwargs)
        self.write(')')
        if isinstance(replacement, str) and replacement.startswith('.'):
            self.write(replacement)

    def visit_Name(self, node):
        if self.in_class and (node.id == JavaScriptGenerator.THIS):
            # While in class definition, replace self with this
            self.write('this')
        else:
            super().visit_Name(node)

    # ast.Constant is new in Python 3.6 and it replaces ast.Bytes,
    # ast.Ellipsis, ast.NameConstant, ast.Num, ast.Str in Python 3.8
    def visit_Constant(self, node):
        value = node.value

        if value is None:
            self.write('null')
        elif value is False:
            # false is all lowercase in JavaScript
            self.write('false')
        elif value is True:
            # true is all lowercase in JavaScript
            self.write('true')
        else:
            super().visit_Constant(node)

    def visit_JoinedStr(self, node):
        """Translate Python f-string as JavaScript template literal.

        The code is a modified version of _handle_string_constant()
        from the parent class.
        """
        # embedded is used to control when we might want
        # to use a triple-quoted string.  We determine
        # if we are in an assignment and/or in an expression
        precedence = self.get__pp(node)
        embedded = ((precedence > _PRECEDENCE.Expr) +
                    (precedence >= _PRECEDENCE.Assign))

        # Flush any pending newlines, because we're about
        # to severely abuse the result list.
        self.write('')
        result = self.result

        # Calculate the string representing the line
        # we are working on, up to but not including
        # the string we are adding.

        res_index, str_index = self.colinfo
        current_line = self.result[res_index:]
        if str_index:
            current_line[0] = current_line[0][str_index:]
        current_line = ''.join(current_line)

        has_ast_constant = sys.version_info >= (3, 6)

        # Handle new f-strings.  This is a bit complicated, because
        # the tree can contain subnodes that recurse back to JoinedStr
        # subnodes...

        def recurse(node):
            for value in node.values:
                if isinstance(value, ast.Str):
                    self.write(value.s)
                elif isinstance(value, ast.FormattedValue):
                    self.write('${ ')
                    set_precedence(value, value.value)
                    self.visit(value.value)
                    if value.conversion != -1:
                        self.write('!%s' % chr(value.conversion))
                    if value.format_spec is not None:
                        self.write(':')
                        recurse(value.format_spec)
                    self.write(' }')
                elif has_ast_constant and isinstance(value, ast.Constant):
                    self.write(value.value)
                else:
                    kind = type(value).__name__
                    assert False, 'Invalid node %s inside JoinedStr' % kind

        index = len(result)
        recurse(node)

        # Flush trailing newlines (so that they are part of mystr)
        self.write('')
        mystr = ''.join(result[index:])
        del result[index:]
        self.colinfo = res_index, str_index  # Put it back like we found it
        uni_lit = False  # No formatted byte strings

        mystr = pretty_string(mystr, embedded, current_line, uni_lit)

        # Replace quotes with the backtick
        if mystr.startswith(("'''", '"""')):
            mystr = '`' + mystr[3:-3] + '`'
        else:
            mystr = '`' + mystr[1:-1] + '`'

        self.write(mystr)

        lf = mystr.rfind('\n') + 1
        if lf > 0:
            self.colinfo = len(result) - 1, lf

    def visit_Tuple(self, node):
        # JavaScript does not have a separate Tuple type
        self.visit_List(node)

    def visit_Set(self, node):
        self.write(JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP['set'])
        self.write('(')
        if len(node.elts) > 0:
            with self.delimit('[]'):
                self.comma_list(node.elts)
        self.write(')')

    def visit_Dict(self, node):
        self.write(JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP['dict'])
        self.write('(')
        if len(node.keys) > 0:
            with self.delimit('[]'):
                for idx, (key, value) in enumerate(zip(node.keys, node.values)):
                    if idx > 0:
                        self.write(', ')
                    if key:
                        set_precedence(_PRECEDENCE.Comma, value)
                        self.write('[', key, ', ', value, ']')
                    else:
                        self.write('**', value)
        self.write(')')

    def visit_BinOp(self, node):
        if isinstance(node.op, ast.FloorDiv):
            # JavaScript does not have a floor division operator
            # So substitute with a division wrapped in Math.floor()
            op, left, right = node.op, node.left, node.right
            with self.delimit(node, op) as delimiters:
                p = delimiters.p
                set_precedence(p, left)
                set_precedence(p + 1, right)
                self.write('Math.floor', '(', left, ' / ', right, ')')
        else:
            super().visit_BinOp(node)

    # Override to discard delimiters as needed
    def visit_UnaryOp(self, node):
        with self.delimit(node, node.op) as delimiters:
            if self.discard_numeric_delim_for_const:
                delimiters.discard = True
            set_precedence(delimiters.p, node.operand)
            # In Python 2.x, a unary negative of a literal
            # number is merged into the number itself.  This
            # bit of ugliness means it is useful to know
            # what the parent operation was...
            node.operand._p_op = node.op
            sym = self.get_op_symbol(node.op)
            self.write(sym, ' ' if sym.isalpha() else '', node.operand)

    def visit_Subscript(self, node):
        if isinstance(node.slice, (ast.Slice, ast.Tuple)):
            set_precedence(node, node.slice)
            self.write(node.value, node.slice)
        else:
            super().visit_Subscript(node)

    def visit_Slice(self, node):
        set_precedence(node, node.lower, node.upper, node.step)
        self.write('.slice', '(', node.lower or '0')
        # This comma must be written out explicitly and not conditional.
        # Otherwise, in case node.upper is missing but node.step is not
        # node.step would look like node.upper
        self.write(', ')
        self.conditional_write(node.upper)
        if node.step is not None:
            # JavaScript .slice() does not support the step argument
            # node.step is output to aid manual translation
            self.write(', ')
            if not (isinstance(node.step, ast.Name) and
                    node.step.id == 'None'):
                self.visit(node.step)
        self.write(')')

    def visit_Lambda(self, node):
        """Translate lambda function as arrow function."""
        with self.delimit(node) as delimiters:
            set_precedence(delimiters.p, node.body)
            self.write('(')
            self.visit_arguments(node.args)
            self.write(')', ' => ', '(', node.body, ')')

    def visit_GeneratorExp(self, node):
        # JavaScript does not have a separate generator expression
        self.visit_ListComp(node)

    def visit_SetComp(self, node):
        self.write(JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP['set'])
        with self.delimit():
            self.write(node.elt, *node.generators)

    def visit_DictComp(self, node):
        self.write(JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP['dict'])
        with self.delimit():
            self.write('[', node.key, ', ', node.value, ']',
                       *node.generators)

    def visit_IfExp(self, node):
        """Translate if expression as ternary operator."""
        with self.delimit(node) as delimiters:
            set_precedence(delimiters.p + 1, node.body, node.test)
            set_precedence(delimiters.p, node.orelse)
            self.write('(', node.test, ')', ' ? ', node.body, ' : ', node.orelse)

    def visit_Module(self, node):
        if self.write_docstring(node):
            # Drop the docstring in the body
            # if it is successfully written as a comment
            start = 1
        else:
            start = 0
        self.write(*node.body[start:])

def canonical(srctxt):
    return textwrap.dedent(srctxt).strip()

def astorexpr(x):
    return eval(to_source(ast.Expression(body=x)))

def astornum(x):
    return astorexpr(ast.Num(n=x))

class Comparisons(object):

    to_source = staticmethod(to_source)

    def assertAstEqual(self, ast1, ast2):
        dmp1 = dump_tree(ast1)
        dmp2 = dump_tree(ast2)
        self.assertEqual(dmp1, dmp2)

    def assertAstEqualsSource(self, tree, source):
        self.assertEqual(self.to_source(tree).rstrip(), source)

    def assertAstRoundtrips(self, srctxt):
        """This asserts that the reconstituted source
           code can be compiled into the exact same AST
           as the original source code.
        """
        srctxt = canonical(srctxt)
        srcast = ast.parse(srctxt)
        dsttxt = self.to_source(srcast)
        dstast = ast.parse(dsttxt)
        self.assertAstEqual(srcast, dstast)

    def assertAstRoundtripsGtVer(self, source, min_should_work,
                                 max_should_error=None):
        if max_should_error is None:
            max_should_error = min_should_work[0], min_should_work[1] - 1
        if sys.version_info >= min_should_work:
            self.assertAstRoundtrips(source)
        elif sys.version_info <= max_should_error:
            self.assertRaises(SyntaxError, ast.parse, source)

    def assertSrcRoundtrips(self, srctxt):
        """This asserts that the reconstituted source
           code is identical to the original source code.
           This is a much stronger statement than assertAstRoundtrips,
           which may not always be appropriate.
        """
        srctxt = canonical(srctxt)
        self.assertAstEqualsSource(ast.parse(srctxt), srctxt)

        # Test a comment is ignored
        self.assertAstEqualsSource(ast.parse('# Comment\n' + srctxt), srctxt)
        self.assertAstEqualsSource(ast.parse(srctxt + ' # Comment\n'), srctxt)
        self.assertAstEqualsSource(
            ast.parse('# Comment\n' + srctxt + ' # Comment\n'), srctxt)

    def assertSrcDoesNotRoundtrip(self, srctxt):
        srctxt = canonical(srctxt)
        self.assertNotEqual(self.to_source(ast.parse(srctxt)).rstrip(),
                            srctxt)

    def assertSrcRoundtripsGtVer(self, source, min_should_work,
                                 max_should_error=None):
        if max_should_error is None:
            max_should_error = min_should_work[0], min_should_work[1] - 1
        if sys.version_info >= min_should_work:
            self.assertSrcRoundtrips(source)
        elif sys.version_info <= max_should_error:
            self.assertRaises(SyntaxError, ast.parse, source)


class CodegenTestCase(unittest.TestCase, Comparisons):

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "ast.Constant introduced in Python 3.6")
    def test_ExplicitNodeVisitor(self):
        visitor = ExplicitNodeVisitor()
        # visit_Constant() is inherited from ast.NodeVisitor
        visitor.visit(ast.Constant(value=None))
        self.assertRaises(AttributeError, visitor.visit,
                          ast.Assign(targets=[ast.Name(id='spam')],
                                     value=ast.Constant(value=None)))

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "ast.Constant introduced in Python 3.6")
    def test_Delimit(self):
        node = ast.Constant(value=None)
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            pass
        self.assertEqual(visitor.result, ['(', ')'])
        with Delimit(visitor, node):
            visitor.write('spam')
        self.assertEqual(visitor.result, ['(', ')', '(', 'spam', ')'])
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            visitor.write('spam')
            visitor.write('foobar')
        self.assertEqual(visitor.result, ['(', 'spam', 'foobar', ')'])

        for delimiters in ['', '~', 'spam', 'foobar', '()', '[]', '{}', '<>']:
            if len(delimiters) < 2:
                expected = list('()')
            else:
                expected = list(delimiters[:2])

            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                pass
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                pass
            self.assertEqual(visitor.result, expected)

            expected.insert(1, 'spam')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)

            expected.insert(2, 'foobar')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "ast.Constant introduced in Python 3.6")
    def test_Delimit_discard(self):
        node = ast.Constant(value=None)
        visitor = SourceGenerator()
        with Delimit(visitor, node) as d:
            self.assertEqual(d.result, visitor.result)
            self.assertEqual(d.p, get_op_precedence(node))
            self.assertEqual(d.pp, visitor.get__pp(node))
            self.assertFalse(d.discard)
            d.discard = True
        self.assertEqual(visitor.result, [''])
        visitor = SourceGenerator()
        with Delimit(visitor, node) as d:
            d.discard = True
            visitor.write('spam')
        self.assertEqual(visitor.result, ['', 'spam'])
        with Delimit(visitor, node) as d:
            d.discard = True
            visitor.write('spam')
            visitor.write('foobar')
        self.assertEqual(visitor.result, ['', 'spam', '', 'spam', 'foobar'])

        for delimiters in ['', '~', 'spam', 'foobar', '()', '[]', '{}', '<>']:
            expected = ['']
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters) as d:
                d.discard = True
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node) as d:
                d.discard = True
            self.assertEqual(visitor.result, expected)

            expected.append('spam')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters) as d:
                d.discard = True
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node) as d:
                d.discard = True
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)

            expected.append('foobar')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters) as d:
                d.discard = True
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node) as d:
                d.discard = True
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "ast.Constant introduced in Python 3.6")
    def test_Delimit_pp(self):
        node = ast.Constant(value=None)
        node._pp = 0
        visitor = SourceGenerator()
        with Delimit(visitor, node) as d:
            self.assertEqual(d.result, visitor.result)
            self.assertEqual(d.p, get_op_precedence(node))
            self.assertEqual(d.pp, 0)
            self.assertTrue(d.discard)
        self.assertEqual(visitor.result, [''])
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            visitor.write('spam')
        self.assertEqual(visitor.result, ['', 'spam'])
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            visitor.write('spam')
            visitor.write('foobar')
        self.assertEqual(visitor.result, ['', 'spam', 'foobar'])

        for delimiters in ['', '~', 'spam', 'foobar', '()', '[]', '{}', '<>']:
            expected = ['']
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                pass
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                pass
            self.assertEqual(visitor.result, expected)

            expected.append('spam')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)

            expected.append('foobar')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)


        node._pp = _MAX_PRECEDENCE
        visitor = SourceGenerator()
        with Delimit(visitor, node) as d:
            self.assertEqual(d.result, visitor.result)
            self.assertEqual(d.p, get_op_precedence(node))
            self.assertEqual(d.pp, _MAX_PRECEDENCE)
            self.assertFalse(d.discard)
        self.assertEqual(visitor.result, ['(', ')'])
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            visitor.write('spam')
        self.assertEqual(visitor.result, ['(', 'spam', ')'])
        visitor = SourceGenerator()
        with Delimit(visitor, node):
            visitor.write('spam')
            visitor.write('foobar')
        self.assertEqual(visitor.result, ['(', 'spam', 'foobar', ')'])

        for delimiters in ['', '~', 'spam', 'foobar', '()', '[]', '{}', '<>']:
            if len(delimiters) < 2:
                expected = list('()')
            else:
                expected = list(delimiters[:2])

            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                pass
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                pass
            self.assertEqual(visitor.result, expected)

            expected.insert(1, 'spam')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
            self.assertEqual(visitor.result, expected)

            expected.insert(2, 'foobar')
            visitor = SourceGenerator()
            with Delimit(visitor, node, delimiters):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)
            visitor = SourceGenerator()
            with Delimit(visitor, delimiters, node):
                visitor.write('spam')
                visitor.write('foobar')
            self.assertEqual(visitor.result, expected)

    def test_imports(self):
        source = "import ast"
        self.assertSrcRoundtrips(source)
        source = "import operator as op"
        self.assertSrcRoundtrips(source)
        source = "from math import floor"
        self.assertSrcRoundtrips(source)
        source = "from .. import foobar"
        self.assertSrcRoundtrips(source)
        source = "from ..aaa import foo, bar as bar2"
        self.assertSrcRoundtrips(source)

    def test_empty_iterable_literals(self):
        self.assertSrcRoundtrips('()')
        self.assertSrcRoundtrips('[]')
        self.assertSrcRoundtrips('{}')
        # Python has no literal for empty sets, but code_gen should produce an
        # expression that evaluates to one.
        self.assertEqual(astorexpr(ast.Set([])), set())

    def test_dictionary_literals(self):
        source = "{'a': 1, 'b': 2}"
        self.assertSrcRoundtrips(source)
        another_source = "{'nested': ['structures', {'are': 'important'}]}"
        self.assertSrcRoundtrips(another_source)

    def test_try_expect(self):
        source = """
            try:
                'spam'[10]
            except IndexError:
                pass"""
        self.assertAstRoundtrips(source)

        source = """
            try:
                'spam'[10]
            except IndexError as exc:
                sys.stdout.write(exc)"""
        self.assertAstRoundtrips(source)

        source = """
            try:
                'spam'[10]
            except IndexError as exc:
                sys.stdout.write(exc)
            else:
                pass
            finally:
                pass"""
        self.assertAstRoundtrips(source)
        source = """
            try:
                size = len(iterable)
            except (TypeError, AttributeError):
                pass
            else:
                if n >= size:
                    return sorted(iterable, key=key, reverse=True)[:n]"""
        self.assertAstRoundtrips(source)

    def test_del_statement(self):
        source = "del l[0]"
        self.assertSrcRoundtrips(source)
        source = "del obj.x"
        self.assertSrcRoundtrips(source)

    def test_arguments(self):
        source = """
            j = [1, 2, 3]


            def test(a1, a2, b1=j, b2='123', b3={}, b4=[]):
                pass"""
        self.assertSrcRoundtrips(source)

    @unittest.skipUnless(sys.version_info >= (3, 8, 0, "alpha", 4),
                         "positional only arguments introduced in Python 3.8")
    def test_positional_only_arguments(self):
        source = """
        def test(a, b, /, c, *, d, **kwargs):
            pass


        def test(a=3, b=4, /, c=7):
            pass


        def test(a, b=4, /, c=8, d=9):
            pass
        """
        self.assertSrcRoundtrips(source)

    def test_pass_arguments_node(self):
        source = canonical("""
            j = [1, 2, 3]


            def test(a1, a2, b1=j, b2='123', b3={}, b4=[]):
                pass""")
        root_node = ast.parse(source)
        arguments_node = [n for n in ast.walk(root_node)
                          if isinstance(n, ast.arguments)][0]
        self.assertAstEqualsSource(arguments_node,
                                   "a1, a2, b1=j, b2='123', b3={}, b4=[]")
        source = """
            def call(*popenargs, timeout=None, **kwargs):
                pass"""
        # Probably also works on < 3.4, but doesn't work on 2.7...
        self.assertSrcRoundtripsGtVer(source, (3, 4), (2, 7))

    def test_attribute(self):
        self.assertSrcRoundtrips("x.foo")
        self.assertSrcRoundtrips("(5).foo")

    def test_matrix_multiplication(self):
        for source in ("(a @ b)", "a @= b"):
            self.assertAstRoundtripsGtVer(source, (3, 5))

    def test_multiple_call_unpackings(self):
        source = """
            my_function(*[1], *[2], **{'three': 3}, **{'four': 'four'})"""
        self.assertSrcRoundtripsGtVer(source, (3, 5))

    def test_right_hand_side_dictionary_unpacking(self):
        source = """
            our_dict = {'a': 1, **{'b': 2, 'c': 3}}"""
        self.assertSrcRoundtripsGtVer(source, (3, 5))

    def test_dictionary_unpacking_parens(self):
        self.assertSrcRoundtripsGtVer("f(**x)", (3, 5))
        self.assertSrcRoundtripsGtVer("{**x}", (3, 5))
        self.assertSrcRoundtripsGtVer("f(**([] or 5))", (3, 5))
        self.assertSrcRoundtripsGtVer("{**([] or 5)}", (3, 5))

    def test_async_def_with_for(self):
        source = """
            async def read_data(db):
                async with connect(db) as db_cxn:
                    data = await db_cxn.fetch('SELECT foo FROM bar;')
                async for datum in data:
                    if quux(datum):
                        return datum"""
        self.assertSrcRoundtripsGtVer(source, (3, 5))

    def test_double_await(self):
        source = """
            async def foo():
                return await (await bar())"""
        self.assertSrcRoundtripsGtVer(source, (3, 5))

    def test_class_definition_with_starbases_and_kwargs(self):
        source = """
            class TreeFactory(*[FactoryMixin, TreeBase], **{'metaclass': Foo}):
                pass"""
        self.assertSrcRoundtripsGtVer(source, (3, 0))

    def test_yield(self):
        source = "yield"
        self.assertAstRoundtrips(source)
        source = """
        def dummy():
            yield"""
        self.assertAstRoundtrips(source)
        source = "foo((yield bar))"
        self.assertAstRoundtrips(source)
        source = "(yield bar)()"
        self.assertAstRoundtrips(source)
        source = "return (yield 1)"
        self.assertAstRoundtrips(source)
        source = "return (yield from sam())"
        self.assertAstRoundtripsGtVer(source, (3, 3))
        source = "((yield a) for b in c)"
        self.assertAstRoundtrips(source)
        source = "[(yield)]"
        self.assertAstRoundtrips(source)
        source = "if (yield): pass"
        self.assertAstRoundtrips(source)
        source = "if (yield from foo): pass"
        self.assertAstRoundtripsGtVer(source, (3, 3))
        source = "(yield from (a, b))"
        self.assertAstRoundtripsGtVer(source, (3, 3))
        source = "yield from sam()"
        self.assertSrcRoundtripsGtVer(source, (3, 3))

    def test_with(self):
        source = """
            with foo:
                pass
        """
        self.assertSrcRoundtrips(source)
        source = """
            with foo as bar:
                pass
        """
        self.assertSrcRoundtrips(source)
        source = """
            with foo as bar, mary, william as bill:
                pass
        """
        self.assertAstRoundtripsGtVer(source, (2, 7))

    def test_huge_int(self):
        for n in (10**1000,
                  0xdfa21cd2a530ccc8c870aa60d9feb3b35deeab81c3215a96557abbd683d21f4600f38e475d87100da9a4404220eeb3bb5584e5a2b5b48ffda58530ea19104a32577d7459d91e76aa711b241050f4cc6d5327ccee254f371bcad3be56d46eb5919b73f20dbdb1177b700f00891c5bf4ed128bb90ed541b778288285bcfa28432ab5cbcb8321b6e24760e998e0daa519f093a631e44276d7dd252ce0c08c75e2ab28a7349ead779f97d0f20a6d413bf3623cd216dc35375f6366690bcc41e3b2d5465840ec7ee0dc7e3f1c101d674a0c7dbccbc3942788b111396add2f8153b46a0e4b50d66e57ee92958f1c860dd97cc0e40e32febff915343ed53573142bdf4b):
            self.assertEqual(astornum(n), n)

    def test_complex(self):
        source = """
            (3) + (4j) + (1+2j) + (1+0j)
        """
        self.assertAstRoundtrips(source)

        self.assertIsInstance(astornum(1+0j), complex)

    def test_inf(self):
        source = """
            (1e1000) + (-1e1000) + (1e1000j) + (-1e1000j)
        """
        self.assertAstRoundtrips(source)
        # We special case infinities in code_gen. So we will
        # return the same AST construction but it won't
        # roundtrip to 'source'. See the SourceGenerator.visit_Num
        # method for details. (#82)
        source = 'a = 1e400'
        self.assertAstRoundtrips(source)
        # Returns 'a = 1e1000'.
        self.assertSrcDoesNotRoundtrip(source)

        self.assertIsInstance(astornum((1e1000+1e1000)+0j), complex)

    def test_nan(self):
        self.assertTrue(math.isnan(astornum(float('nan'))))

        v = astornum(complex(-1e1000, float('nan')))
        self.assertEqual(v.real, -1e1000)
        self.assertTrue(math.isnan(v.imag))

        v = astornum(complex(float('nan'), -1e1000))
        self.assertTrue(math.isnan(v.real))
        self.assertEqual(v.imag, -1e1000)

    def test_unary(self):
        source = """
            -(1) + ~(2) + +(3)
        """
        self.assertAstRoundtrips(source)

    def test_pow(self):
        source = """
            (-2) ** (-3)
        """
        self.assertAstRoundtrips(source)
        source = """
            (+2) ** (+3)
        """
        self.assertAstRoundtrips(source)
        source = """
            2 ** 3 ** 4
        """
        self.assertAstRoundtrips(source)
        source = """
            -2 ** -3
        """
        self.assertAstRoundtrips(source)
        source = """
            -2 ** -3 ** -4
        """
        self.assertAstRoundtrips(source)
        source = """
            -((-1) ** other._sign)
            (-1) ** self._sign
        """
        self.assertAstRoundtrips(source)

    def test_comprehension(self):
        source = """
            ((x,y) for x,y in zip(a,b) if a)
        """
        self.assertAstRoundtrips(source)
        source = """
            fields = [(a, _format(b)) for (a, b) in iter_fields(node) if a]
        """
        self.assertAstRoundtrips(source)
        source = """
            ra = np.fromiter(((i * 3, i * 2) for i in range(10)),
                                n, dtype='i8,f8')
        """
        self.assertAstRoundtrips(source)

    def test_async_comprehension(self):
        source = """
            async def f():
                [(await x) async for x in y]
                [(await i) for i in b if await c]
                (await x async for x in y)
                {i for i in b async for i in a if await i for b in i}
        """
        self.assertSrcRoundtripsGtVer(source, (3, 6))

    def test_tuple_corner_cases(self):
        source = """
            a = ()
        """
        self.assertAstRoundtrips(source)
        source = """
            assert (a, b), (c, d)
        """
        self.assertAstRoundtrips(source)
        source = """
            return UUID(fields=(time_low, time_mid, time_hi_version,
                  clock_seq_hi_variant, clock_seq_low, node), version=1)
        """
        self.assertAstRoundtrips(source)
        source = """
            raise(os.error, ('multiple errors:', errors))
        """
        self.assertAstRoundtrips(source)
        source = """
            exec(expr, global_dict, local_dict)
        """
        self.assertAstRoundtrips(source)
        source = """
            with (a, b) as (c, d):
                pass
        """
        self.assertAstRoundtrips(source)
        self.assertAstRoundtrips(source)
        source = """
            with (a, b) as (c, d), (e,f) as (h,g):
                pass
        """
        self.assertAstRoundtripsGtVer(source, (2, 7))
        source = """
            Pxx[..., (0,-1)] = xft[..., (0,-1)]**2
        """
        self.assertAstRoundtripsGtVer(source, (2, 7))
        source = """
            responses = {
                v: (v.phrase, v.description)
                for v in HTTPStatus.__members__.values()
            }
        """
        self.assertAstRoundtripsGtVer(source, (2, 7))

    def test_output_formatting(self):
        source = """
            __all__ = ['ArgumentParser', 'ArgumentError', 'ArgumentTypeError',
                'FileType', 'HelpFormatter', 'ArgumentDefaultsHelpFormatter',
                'RawDescriptionHelpFormatter', 'RawTextHelpFormatter', 'Namespace',
                'Action', 'ONE_OR_MORE', 'OPTIONAL', 'PARSER', 'REMAINDER', 'SUPPRESS',
                'ZERO_OR_MORE']
        """  # NOQA
        self.maxDiff = 2000
        self.assertSrcRoundtrips(source)

    def test_elif(self):
        source = """
            if a:
                b
            elif c:
                d
            elif e:
                f
            else:
                g
        """
        self.assertSrcRoundtrips(source)

    def test_elif_fold(self):
        """Test the elif code greedily folds."""
        source = """
            if a:
                b
            elif c:
                d
            else:
                if e:
                    f
        """
        self.assertSrcDoesNotRoundtrip(source)

        expected = """\
if a:
    b
elif c:
    d
elif e:
    f"""
        srctxt = canonical(source)
        self.assertAstEqual(ast.parse(srctxt), ast.parse(expected))
        self.assertAstEqualsSource(ast.parse(srctxt), expected)

        source = """
            if a:
                b
            else:
                if c:
                    d
                else:
                    if e:
                        f
        """
        self.assertSrcDoesNotRoundtrip(source)
        srctxt = canonical(source)
        self.assertAstEqual(ast.parse(srctxt), ast.parse(expected))
        self.assertAstEqualsSource(ast.parse(srctxt), expected)

    def test_fstrings(self):
        source = """
        x = f'{x}'
        x = f'{x.y}'
        x = f'{int(x)}'
        x = f'a{b:c}d'
        x = f'a{b!s:c{d}e}f'
        x = f'{x + y}'
        x = f'""'
        x = f'"\\''
        """
        self.assertSrcRoundtripsGtVer(source, (3, 6))
        source = """
        a_really_long_line_will_probably_break_things = (
            f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')
        """
        self.assertSrcRoundtripsGtVer(source, (3, 6))
        source = """
        return f"functools.{qualname}({', '.join(args)})"
        """
        self.assertSrcRoundtripsGtVer(source, (3, 6))

    def test_assignment_expr(self):
        cases = (
            "(x := 3)",
            "1 + (x := y)",
            "x = (y := 0)",
            "1 + (p := 1 if 2 else 3)",
            "[y := f(x), y**2, y**3]",
            "(2 ** 3 * 4 + 5 and 6, x := 2 ** 3 * 4 + 5 and 6)",
            "foo(x := 3, cat='vector')",
            "foo(x=(y := f(x)))",
            "any(len(longline := line) >= 100 for line in lines)",
            "[[y := f(x), x/y] for x in range(5)]",
            "lambda: (x := 1)",
            "def foo(answer=(p := 42)): pass",
            "def foo(answer: (p := 42) = 5): pass",
            "if reductor := dispatch_table.get(cls): pass",
            "while line := fp.readline(): pass",
            "while (command := input('> ')) != 'quit': pass")
        for case in cases:
            self.assertAstRoundtripsGtVer(case, (3, 8))

    @unittest.skipUnless(sys.version_info <= (3, 3),
                         "ast.Name used for True, False, None until Python 3.4")
    def test_deprecated_constants_as_name(self):
        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Name(id='True')),
            "spam = True")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Name(id='False')),
            "spam = False")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Name(id='None')),
            "spam = None")

    @unittest.skipUnless(sys.version_info >= (3, 4),
                         "ast.NameConstant introduced in Python 3.4")
    def test_deprecated_name_constants(self):
        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.NameConstant(value=True)),
            "spam = True")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.NameConstant(value=False)),
            "spam = False")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.NameConstant(value=None)),
            "spam = None")

    def test_deprecated_constant_nodes(self):
        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Num(3)),
            "spam = 3")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Num(-93)),
            "spam = -93")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Num(837.3888)),
            "spam = 837.3888")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Num(-0.9877)),
            "spam = -0.9877")

        self.assertAstEqualsSource(ast.Ellipsis(), "...")

        if sys.version_info >= (3, 0):
            self.assertAstEqualsSource(
                ast.Assign(targets=[ast.Name(id='spam')], value=ast.Bytes(b"Bytes")),
                "spam = b'Bytes'")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Str("String")),
            "spam = 'String'")

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "ast.Constant introduced in Python 3.6")
    def test_constant_nodes(self):
        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=3)),
            "spam = 3")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=-93)),
            "spam = -93")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=837.3888)),
            "spam = 837.3888")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=-0.9877)),
            "spam = -0.9877")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=True)),
            "spam = True")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=False)),
            "spam = False")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value=None)),
            "spam = None")

        self.assertAstEqualsSource(ast.Constant(value=Ellipsis), "...")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(b"Bytes")),
            "spam = b'Bytes'")

        self.assertAstEqualsSource(
            ast.Assign(targets=[ast.Name(id='spam')], value=ast.Constant(value="String")),
            "spam = 'String'")

    def test_annassign(self):
        source = """
            a: int
            (a): int
            a.b: int
            (a.b): int
            b: Tuple[int, str, ...]
            c.d[e].f: Any
            q: 3 = (1, 2, 3)
            t: Tuple[int, ...] = (1, 2, 3)
            some_list: List[int] = []
            (a): int = 0
            a:int = 0
            (a.b): int = 0
            a.b: int = 0
        """
        self.assertAstRoundtripsGtVer(source, (3, 6))

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "typing and annotated assignment was introduced in "
                         "Python 3.6")
    def test_function_typing(self):
        source = canonical("""
        def foo(x : int) ->str:
            i : str = '3'
            return i
        """)
        target = canonical("""
        def foo(x: int) -> str:
            i: str = '3'
            return i
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    def test_compile_types(self):
        code = '(a + b + c) * (d + e + f)\n'
        for mode in 'exec eval single'.split():
            srcast = compile(code, 'dummy', mode, ast.PyCF_ONLY_AST)
            dsttxt = self.to_source(srcast)
            if code.strip() != dsttxt.strip():
                self.assertEqual('(%s)' % code.strip(), dsttxt.strip())

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_sequence(self):
        source = canonical("""
            match command.split():
                case ['quit']:
                    ...
                # sequence pattern
                case [1 | 2]:
                    ...
                # group pattern
                case (1 | 2):
                    ...
        """)
        target = canonical("""
            match command.split():
                case ['quit']:
                    ...
                case [1 | 2]:
                    ...
                case 1 | 2:
                    ...
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_sequence_brackets(self):
        # There is no way to tell if brackets or parentheses were used
        # from the AST. Syntactically they are identical.
        source = canonical("""
            match point:
                case (Point(x1, y1), Point(x2, y2) as p2):
                    ...
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    ...

        """)
        target = canonical("""
            match point:
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    ...
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    ...
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_singleton(self):
        source = canonical("""
            match x:
                case 1:
                    print('Goodbye!')
                    quit_game()
        """)
        target = canonical("""
            match x:
                case 1:
                    print('Goodbye!')
                    quit_game()
        """)
        self.assertAstEqualsSource(ast.parse(source), target)


    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_star(self):
        source = canonical("""
            match x:
                case [1, 2, *rest]:
                    print('Goodbye!')
                    quit_game()
                case [*_]:
                    return 'seq'
        """)
        target = canonical("""
            match x:
                case [1, 2, *rest]:
                    print('Goodbye!')
                    quit_game()
                case [*_]:
                    return 'seq'
        """)
        self.assertAstEqualsSource(ast.parse(source), target)


    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_mapping(self):
        source = canonical("""
            match x:
                case {'text': message, 'color': c, **rest}:
                    pass
                case {1: _, 2: _}:
                    print('You won!')
                    win_game()
                case {**rest}:
                    print('You Lose!')
                    lose_game()
        """)
        target = canonical("""
            match x:
                case {'text': message, 'color': c, **rest}:
                    pass
                case {1: _, 2: _}:
                    print('You won!')
                    win_game()
                case {**rest}:
                    print('You Lose!')
                    lose_game()
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_class(self):
        source = canonical("""
            match point:
                case Point(x=0, y=0):
                    print('Origin')
                case Point(x=0, y=y):
                    print(f'Y={y}')
                case Point(x=x, y=0):
                    print(f'X={x}')
                case Point(1, y=1):
                    print('1, y=1')
                case Point():
                    print('Somewhere else')
                case A.B.C.D:
                    ...
                case _:
                    print('Not a point')
        """)
        target = canonical("""
            match point:
                case Point(x=0, y=0):
                    print('Origin')
                case Point(x=0, y=y):
                    print(f'Y={y}')
                case Point(x=x, y=0):
                    print(f'X={x}')
                case Point(1, y=1):
                    print('1, y=1')
                case Point():
                    print('Somewhere else')
                case A.B.C.D:
                    ...
                case _:
                    print('Not a point')
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_guard(self):
        source = canonical("""
            match point:
                case Point(x, y) if x == y:
                    print(f'Y=X at {x}')
                case Point(x, y) if x in (1, 2, 3):
                    print(f'Not on the diagonal')
                case Point(x, y) if (x := x[:0]):
                    ...

        """)
        target = canonical("""
            match point:
                case Point(x, y) if x == y:
                    print(f'Y=X at {x}')
                case Point(x, y) if x in (1, 2, 3):
                    print(f'Not on the diagonal')
                case Point(x, y) if (x := x[:0]):
                    ...
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_capture(self):
        # For now there is no way to check if there were parentheses around
        # pattern or not, syntactically they are identical
        source = canonical("""
            match point:
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    print('p2')
                case (0 as z) | (1 as z) | (2 as z):
                    ...

        """)
        target = canonical("""
            match point:
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    print('p2')
                case 0 as z | 1 as z | 2 as z:
                    ...
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_or(self):
        source = canonical("""
            match point:
                case [x] | y:
                    ...
                case [x, y] | [z]:
                    ...
                case [x] as y:
                    ...
                case {0: [1, 2, {}] | True} | {1: [[]]} | {0: [1, 2, {}]} | [] | 'X' | {}:
                    ...
        """)
        target = canonical("""
            match point:
                case [x] | y:
                    ...
                case [x, y] | [z]:
                    ...
                case [x] as y:
                    ...
                case {0: [1, 2, {}] | True} | {1: [[]]} | {0: [1, 2, {}]} | [] | 'X' | {}:
                    ...
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_nested(self):
        source = canonical("""
            match match:
                case case:
                    match match:
                        case case:
                            pass
        """)
        target = canonical("""
            match match:
                case case:
                    match match:
                        case case:
                            pass
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_call(self):
        source = canonical("""
            match Seq():
                case bool(z):
                    y = 0
            match [match.group('grade'), match.group('material')]:
                case ['MD' | 'HD', 'SS' as code]:
                    print('You will get here')
        """)
        target = canonical("""
            match Seq():
                case bool(z):
                    y = 0
            match [match.group('grade'), match.group('material')]:
                case ['MD' | 'HD', 'SS' as code]:
                    print('You will get here')
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_num(self):
        source = canonical("""
            match 3:
                case 0 | 1 | 2 | 3:
                    1

        """)
        target = canonical("""
            match 3:
                case 0 | 1 | 2 | 3:
                    1
        """)
        self.assertAstEqualsSource(ast.parse(source), target)

    def test_unicode_literals(self):
        source = """
        from __future__ import (print_function, unicode_literals)
        x = b'abc'
        y = u'abc'
        """
        self.assertAstRoundtrips(source)

    def test_slicing(self):
        source = """
            x[1,2]
            x[...,...]
            x[1,...]
            x[...,3]
            x[:,:]
            x[:,]
            x[1,:]
            x[:,2]
            x[1:2,]
            x[3:4,...]
            x[5:6,7:8]
            x[1:2,3:4]
            x[5:6:7,]
            x[1:2:-3,]
            x[4:5:6,...]
            x[7:8:-9,...]
            x[1:2:3,4:5]
            x[6:7:-8,9:0]
            x[...,1:2]
            x[1:2,3:4]
            x[...,1:2:3]
            x[...,4:5:-6]
            x[1:2,3:4:5]
            x[1:2,3:4:-5]
        """
        self.assertAstRoundtrips(source)

    def test_non_string_leakage(self):
        source = '''
        tar_compression = {'gzip': 'gz', None: ''}
        '''
        self.assertAstRoundtrips(source)

    def test_fstring_trailing_newline(self):
        source = '''
        x = f"""{host}\n\t{port}\n"""
        '''
        self.assertSrcRoundtripsGtVer(source, (3, 6))
        source = '''
        if 1:
            x = f'{host}\\n\\t{port}\\n'
        '''
        self.assertSrcRoundtripsGtVer(source, (3, 6))

    def test_fstring_escaped_braces(self):
        source = '''
        x = f'{{hello world}}'
        '''
        self.assertSrcRoundtripsGtVer(source, (3, 6))
        source = '''
        x = f'{f.name}={{self.{f.name}!r}}'
        '''
        self.assertSrcRoundtripsGtVer(source, (3, 6))

    @unittest.skipUnless(sys.version_info >= (3, 8, 0, "alpha", 4),
                         "f-string debugging introduced in Python 3.8")
    def test_fstring_debugging(self):
        source = """
        x = f'{5=}'
        y = f'{5=!r}'
        z = f'{3*x+15=}'
        f'{x=:}'
        f'{x=:.2f}'
        f'alpha α {pi=} ω omega'
        """
        self.assertAstRoundtripsGtVer(source, (3, 8))

    def test_docstring_global(self):
        source = '''
        SPAM = 42
        """
        docstring
        """
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_function(self):
        source = '''
        def f(arg):
            """
            docstring
            """
            return 3
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_class(self):
        source = '''
        class Class:
            """
            docstring
            """
            pass
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_class_variable(self):
        source = '''
        class Class:
            SPAM = 42
            """
            docstring
            """
            pass
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_method(self):
        source = '''
        class Class:

            def f(arg):
                """
                docstring
                """
                return 3
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_module(self):
        source = '''
        """
        docstring1
        """


        class Class:

            def f(arg):
                pass
        '''
        self.assertSrcRoundtrips(source)

    def test_docstring_multiple(self):
        source = '''\
        """
        docstring1
        """
        SPAM = 42
        """
        docstring
        """


        class Class:
            """
            docstring
            """
            SPAM = 42
            """
            docstring
            """

            def f(arg):
                """
                docstring
                """
                pass
        '''
        self.assertSrcRoundtrips(source)

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                         "type parameter introduced in Python 3.12")
    def test_type_parameter_function(self):
        source = '''
        def f[T](arg: T) -> T:
            return arg


        def f[*V](*args: *V) -> tuple[*V,]:
            return args


        def f[**P](*args: P.args, **kwargs: P.kwargs):
            pass
        '''
        self.assertSrcRoundtrips(source)

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                            "type parameter introduced in Python 3.12")
    def test_type_parameter_class(self):
        source = '''
        class Class[T]:
            pass


        class Class[*V]:
            pass


        class Class[**P]:
            pass
        '''
        self.assertSrcRoundtrips(source)

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                            "type alias statement introduced in Python 3.12")
    def test_type_alias(self):
        source = '''
        type A = int
        type B[T] = T
        type C[*V] = tuple[*V,]
        '''
        self.assertSrcRoundtrips(source)


class GetSymbolTestCase(unittest.TestCase):

    @unittest.skipUnless(sys.version_info >= (3, 5),
                         "ast.MatMult introduced in Python 3.5")
    def test_get_mat_mult(self):
        self.assertEqual('@', SourceGenerator.get_op_symbol(ast.MatMult()))

    def test_op_data(self):
        self.assertEqual(_OP_DATA[0], ['GeneratorExp', '', 1])
        self.assertEqual(_OP_DATA[1], ['Assign', '', 3])

        self.assertEqual(_PRECEDENCE_DATA[ast.GeneratorExp], 1)
        self.assertEqual(_PRECEDENCE_DATA[ast.Assign], 3)
        self.assertEqual(_PRECEDENCE_DATA[ast.Return], 11)
        self.assertEqual(_PRECEDENCE_DATA[ast.Slice], 13)

        self.assertNotIn(ast.GeneratorExp, _SYMBOL_DATA)
        self.assertNotIn(ast.Assign, _SYMBOL_DATA)
        self.assertEqual(_SYMBOL_DATA[ast.Or], 'or')
        self.assertEqual(_SYMBOL_DATA[ast.And], 'and')
        self.assertEqual(_SYMBOL_DATA[ast.Not], 'not')
        self.assertEqual(_SYMBOL_DATA[ast.Eq], '==')
        self.assertEqual(_SYMBOL_DATA[ast.IsNot], 'is not')
        self.assertEqual(_SYMBOL_DATA[ast.Add], '+')
        self.assertEqual(_SYMBOL_DATA[ast.Sub], '-')
        self.assertEqual(_SYMBOL_DATA[ast.FloorDiv], '//')

    def test_get_op_precedence(self):
        for x, y, z in _OP_DATA:
            if x in ('Index', 'ExtSlice', 'Num'):
                # Old classes are deprecated in Python 3.8
                continue
            ast_class = getattr(ast, x, None)
            if ast_class is not None:
                self.assertEqual(z, get_op_precedence(ast_class()))

    def test_get_op_symbol(self):
        for x, y, z in _OP_DATA:
            if x in ('Index', 'ExtSlice', 'Num'):
                # Old classes are deprecated in Python 3.8
                continue
            ast_class = getattr(ast, x, None)
            if ast_class is not None:
                if len(y) > 0:
                    self.assertEqual(y, SourceGenerator.get_op_symbol(
                        ast_class()))
                    self.assertEqual(y, SourceGenerator.get_op_symbol(
                        ast_class(), '%s'))
                else:
                    self.assertEqual('', SourceGenerator.get_op_symbol(
                        ast_class()))
                    self.assertEqual('', SourceGenerator.get_op_symbol(
                        ast_class(), '%s'))

    def test_precedence_object(self):
        self.assertEqual(_PRECEDENCE.GeneratorExp, 1)
        self.assertEqual(_PRECEDENCE.Assign, 3)
        self.assertEqual(_PRECEDENCE.Return, 11)
        self.assertEqual(_PRECEDENCE.Slice, 13)

        for x, y, z in _OP_DATA:
            self.assertEqual(_PRECEDENCE[x], z)
            self.assertEqual(_PRECEDENCE(z), _PRECEDENCE[x])
            self.assertLess(z, _MAX_PRECEDENCE)


class PublicAPITestCase(unittest.TestCase):

    def test_to_source_invalid_customize_generator(self):
        class InvalidGenerator:
            pass

        node = ast.parse('spam = 42')

        with self.assertRaises(TypeError) as cm:
            to_source(node, source_generator_class=InvalidGenerator)
        self.assertEqual(
            str(cm.exception),
            'source_generator_class should be a subclass of SourceGenerator',
        )

        with self.assertRaises(TypeError) as cm:
            to_source(
                node,
                source_generator_class=SourceGenerator(),
            )
        self.assertEqual(
            str(cm.exception),
            'source_generator_class should be a class',
        )


class SourceReprTestCase(unittest.TestCase):
    """
    Tests for helpers in astor.source_repr module.

    Note that these APIs are not public.
    """

    def test_split_lines_unicode_support(self):
        source = ['foobar', 'fo\u00f6b\u00e4r', '\n']
        self.assertEqual(split_lines(source), source)

    def test_wrap_line_unicode_support(self):
        source = ['foobar', 'fo\u00f6b\u00e4r', '\n']
        result = []
        wrap_line(source, result=result)
        self.assertEqual(result, [''] + list(source))

    def test_split_lines(self):
        self.assertEqual(split_lines([]), [])
        self.assertEqual(split_lines(''), [])
        self.assertEqual(split_lines(['']), [])
        self.assertEqual(split_lines('\n'), ['\n'])
        self.assertEqual(split_lines(['\n']), ['\n'])
        self.assertEqual(split_lines('Hello world!'), [])
        self.assertEqual(split_lines(['Hello world!']), [])
        self.assertEqual(split_lines('Hello world!\n'),
                         list('Hello world!\n'))
        self.assertEqual(split_lines(['Hello world!\n']), [])
        self.assertEqual(split_lines(['Hello world!', '\n']),
                         ['Hello world!', '\n'])
        self.assertEqual(split_lines(['Hello', '  world!', '\n']),
                         ['Hello', '  world!', '\n'])
        self.assertEqual(split_lines(['Hello', '  world!\n', '\n']),
                         ['Hello', '  world!\n', '\n'])
        self.assertEqual(split_lines(['Hello', '  world!\n']), [])
        self.assertEqual(split_lines([
            'a_really_long_line_will_probably_break_things = (',
            "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')"
            ]), [])
        self.assertEqual(split_lines([
            'a_really_long_line_will_probably_break_things = (',
            "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')",
            '\n']), [
                '',
                'a_really_long_line_will_probably_break_things = (',
                "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')",
                '\n'])
        self.assertEqual(split_lines([
            "a_really_long_line_will_probably_break_things = f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}'",
            '\n']), [
                '',
                "a_really_long_line_will_probably_break_things = f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}'",
                '\n'])

        for i in range(100):
            self.assertEqual(split_lines('Hello world!', i), [])
            self.assertEqual(split_lines(['Hello world!'], i), [])
            self.assertEqual(split_lines(['Hello world!\n'], i), [])
            if i < 12:
                self.assertEqual(split_lines('Hello world!\n', i),
                                 [''] + list('Hello world!\n'))
                self.assertEqual(split_lines(['Hello world!', '\n'], i),
                                 ['', 'Hello world!', '\n'])
            else:
                self.assertEqual(split_lines('Hello world!\n', i),
                                 list('Hello world!\n'))
                self.assertEqual(split_lines(['Hello world!', '\n'], i),
                                 ['Hello world!', '\n'])
            if i <= 12:
                self.assertEqual(split_lines(['Hello', '  world!', '\n'], i),
                                 ['', 'Hello', '  world!', '\n'])
            else:
                self.assertEqual(split_lines(['Hello', '  world!', '\n'], i),
                                 ['Hello', '  world!', '\n'])
            self.assertEqual(split_lines(['Hello', '  world!\n', '\n'], i),
                             ['Hello', '  world!\n', '\n'])
            self.assertEqual(split_lines(['Hello', '  world!\n'], i), [])
            self.assertEqual(split_lines([
                'a_really_long_line_will_probably_break_things = (',
                "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')"
                ], i), [])
            self.assertEqual(split_lines([
                'a_really_long_line_will_probably_break_things = (',
                "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')",
                '\n'], i), [
                    '',
                    'a_really_long_line_will_probably_break_things = (',
                    "    f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')",
                    '\n'])
            self.assertEqual(split_lines([
                "a_really_long_line_will_probably_break_things = f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}'",
                '\n'], i), [
                    '',
                    "a_really_long_line_will_probably_break_things = f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}'",
                    '\n'])

    def test_total_length(self):
        self.assertEqual(0, total_length(['']))
        self.assertEqual(6, total_length(['foobar']))
        self.assertEqual(7, total_length(['foobar', '\n']))
        self.assertEqual(13, total_length(['foobar', 'fo\u00f6b\u00e4r', '\n']))

    def test_delimiter_groups(self):
        """Test delimiter_groups() requires the delimiters exactly."""
        self.assertEqual(delimiter_groups([]), [])
        self.assertEqual(delimiter_groups(['']), [['']])
        self.assertEqual(delimiter_groups(['foobar']), [['foobar']])
        self.assertEqual(delimiter_groups(['foobar', '\n']),
                         [['foobar', '\n']])
        self.assertEqual(
            delimiter_groups(['foobar', 'fo\u00f6b\u00e4r']),
            [['foobar', 'fo\u00f6b\u00e4r']])
        self.assertEqual(
            delimiter_groups(['foobar', 'fo\u00f6b\u00e4r', '\n']),
            [['foobar', 'fo\u00f6b\u00e4r', '\n']])
        self.assertEqual(delimiter_groups(
            ['foobar', '<', 'fo\u00f6b\u00e4r', '>']),
            [['foobar', '<', 'fo\u00f6b\u00e4r', '>']])
        self.assertEqual(delimiter_groups(
            ['foobar', '<', 'fo\u00f6b\u00e4r', '>', '\n']),
            [['foobar', '<', 'fo\u00f6b\u00e4r', '>', '\n']])
        for d in ['()', '[]', '{}', '():']:
            self.assertEqual(delimiter_groups(
                ['foobar', d[0], 'fo\u00f6b\u00e4r', d[1:]]),
                [['foobar', d[0]], ['fo\u00f6b\u00e4r'], [d[1:]]])
            self.assertEqual(delimiter_groups(
                ['foobar', d[0], 'fo\u00f6b\u00e4r', d[1:], '\n']),
                [['foobar', d[0]], ['fo\u00f6b\u00e4r'],
                 [d[1:], '\n']])

            # Test a close delimiter as a part of a string does not work
            for close in [d[1:] + '?', d[1:] + ' ?']:
                self.assertEqual(delimiter_groups(
                    ['foobar', d[0], 'fo\u00f6b\u00e4r', close]),
                    [['foobar', d[0]]])
                self.assertEqual(delimiter_groups(
                    ['foobar', d[0], 'fo\u00f6b\u00e4r', close, '\n']),
                    [['foobar', d[0]]])

class JavaScriptTestCase(unittest.TestCase):

    def assertTranslation(self, python_source, javascript_source, indent=2):
        """Test python_source is translated to expected javascript_source."""
        tree = ast.parse(canonical(python_source))
        tree_dump = ast.dump(tree, indent=indent)
        self.assertEqual(to_source(tree, ' ' * indent, False,
                                   JavaScriptGenerator).rstrip(),
                         javascript_source)
        # Test the syntax tree was not modified
        self.assertEqual(ast.dump(tree, indent=indent), tree_dump)

    def test_get_op_symbol(self):
        """Test the JavaScript symbols."""
        for ast_class, symbol in [
            (ast.Or(), '||'),
            (ast.And(), '&&'),
            (ast.Not(), '!'),
            (ast.Eq(), '==='),
            (ast.NotEq(), '!=='),
            (ast.Is(), '=='),
            (ast.IsNot(), '!='),
            (ast.In(), 'in'),
            (ast.NotIn(), 'not in'),
            (ast.Add(), '+'),
            (ast.Sub(), '-')]:
            self.assertEqual(JavaScriptGenerator.get_op_symbol(ast_class),
                             symbol)
            self.assertEqual(JavaScriptGenerator.get_op_symbol(
                ast_class, 'foobar %sbaz'), 'foobar ' + symbol + 'baz')

    def test_get_range_arguments(self):
        """Test returning the range arguments from a range() call."""
        for value in [None, 42, '', [],
                      ast.Constant(value=None),
                      ast.Constant(value=42),
                      ast.Name(id='spam', ctx=ast.Store()),
                      ast.Call(func=ast.Name(id='', ctx=ast.Load()),
                               args=[ast.Constant(value=42)]),
                      ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                               args=[])]:
            self.assertEqual(JavaScriptGenerator._get_range_arguments(value),
                             [])

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=42)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 0)
        self.assertEqual(result[1].value, 42)
        self.assertEqual(result[2].value, 1)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=1), ast.Constant(value=10)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 1)
        self.assertEqual(result[1].value, 10)
        self.assertEqual(result[2].value, 1)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=1), ast.Constant(value=100),
                           ast.Constant(value=10)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 1)
        self.assertEqual(result[1].value, 100)
        self.assertEqual(result[2].value, 10)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=10), ast.Constant(value=1)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 10)
        self.assertEqual(result[1].value, 1)
        self.assertEqual(result[2].value, 1)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=100), ast.Constant(value=1),
                           ast.Constant(value=10)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 100)
        self.assertEqual(result[1].value, 1)
        self.assertEqual(result[2].value, 10)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=10), ast.Constant(value=1),
                           ast.UnaryOp(op=ast.USub(),
                                       operand=ast.Constant(value=1))]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 10)
        self.assertEqual(result[1].value, 1)
        self.assertIsInstance(result[2].op, ast.USub)
        self.assertEqual(result[2].operand.value, 1)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=100), ast.Constant(value=1),
                           ast.UnaryOp(op=ast.USub(),
                                       operand=ast.Constant(value=10))]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 100)
        self.assertEqual(result[1].value, 1)
        self.assertIsInstance(result[2].op, ast.USub)
        self.assertEqual(result[2].operand.value, 10)

        result = JavaScriptGenerator._get_range_arguments(
            ast.Call(func=ast.Name(id='range', ctx=ast.Load()),
                     args=[ast.Constant(value=1), ast.Constant(value=2),
                           ast.Constant(value=3), ast.Constant(value=4)]))
        self.assertEqual(len(result), 3)
        self.assertEqual(result[0].value, 1)
        self.assertEqual(result[1].value, 2)
        self.assertEqual(result[2].value, 3)

    def test_get_variables(self):
        """Test returning all assignment target names under node."""
        for value in [None, 42, '', [],
                      ast.Constant(value=None),
                      ast.Constant(value=42),
                      ast.Call(func=ast.Name(id='', ctx=ast.Load()),
                               args=[ast.Constant(value=42)])]:
            self.assertEqual(JavaScriptGenerator._get_variables(value, {}),
                             [])
            for i in range(10):
                self.assertEqual(JavaScriptGenerator._get_variables(
                    value, {'spam': i}), [])

        for value in [ast.Name(id='spam', ctx=ast.Store()),
                      ast.Assign(
                          targets=[ast.Name(id='spam', ctx=ast.Store())],
                          value=ast.Constant(value=None)),
                      # Test the target of For loop is found
                      ast.For(target=[ast.Name(id='spam', ctx=ast.Store())])]:
            self.assertEqual(JavaScriptGenerator._get_variables(value, {}),
                             [])
            for i in range(10):
                self.assertEqual(JavaScriptGenerator._get_variables(
                    value, {'foobar': i}), [])
            for i in range(2):
                self.assertEqual(JavaScriptGenerator._get_variables(
                    value, {'spam': i}), [])
            for i in range(2, 10):
                self.assertEqual(JavaScriptGenerator._get_variables(
                    value, {'spam': i}), ['spam'])

        # Test multiple target names
        value = ast.FunctionDef(body=[
            ast.Name(id='foo', ctx=ast.Store()),
            ast.Assign(targets=[ast.Name(id='bar', ctx=ast.Store())],
                       value=ast.Constant(value=None)),
            ast.Name(id='foo', ctx=ast.Store()),
            ast.For(target=[ast.Name(id='baz', ctx=ast.Store())])])
        self.assertEqual(JavaScriptGenerator._get_variables(value, {}),
                         [])
        for i in range(10):
            self.assertEqual(JavaScriptGenerator._get_variables(
                value, {'spam': i}), [])
        self.assertEqual(JavaScriptGenerator._get_variables(
            value, {'foo': 0, 'bar': 1, 'baz': 2}), ['baz'])
        self.assertEqual(JavaScriptGenerator._get_variables(
            value, {'foo': 1, 'bar': 2, 'baz': 3}), ['bar', 'baz'])
        for i in range(2):
            self.assertEqual(JavaScriptGenerator._get_variables(
                value, {'foo': i, 'bar': i, 'baz': i}), [])
        for i in range(2, 10):
            self.assertEqual(JavaScriptGenerator._get_variables(
                value, {'foo': i, 'bar': i, 'baz': i}), ['bar', 'baz', 'foo'])

    def test_is_generator(self):
        """Test if a function definition is for a generator."""
        for value in [None, 42, '', [],
                      ast.Constant(value=None),
                      ast.Constant(value=42),
                      ast.Name(id='spam', ctx=ast.Store()),
                      ast.Call(func=ast.Name(id='', ctx=ast.Load()),
                               args=[ast.Constant(value=42)])]:
            self.assertFalse(JavaScriptGenerator._is_generator(value))
            if isinstance(value, ast.AST):
                self.assertTrue(JavaScriptGenerator._is_generator(
                    ast.Yield(value)))

    def test_imports(self):
        source = "import ast"
        self.assertTranslation(source, 'import { ast };')
        source = "import operator as op"
        self.assertTranslation(source, 'import { operator as op };')
        source = "from math import floor"
        self.assertTranslation(source, 'import { floor } from "math";')
        source = "from .. import foobar"
        self.assertTranslation(source, 'import { foobar } from "..";')
        source = "from ..aaa import foo, bar as bar2"
        self.assertTranslation(
            source, 'import { foo, bar as bar2 } from "..aaa";')

    def test_empty_iterable_literals(self):
        self.assertTranslation('()', '[];')
        self.assertTranslation('[]', '[];')
        self.assertTranslation('{}', 'new Map();')

    def test_dictionary_literals(self):
        source = "{'a': 1, 'b': 2}"
        self.assertTranslation(source, "new Map([['a', 1], ['b', 2]]);")
        another_source = "{'nested': ['structures', {'are': 'important'}]}"
        self.assertTranslation(another_source, """\
new Map([['nested', ['structures', new Map([['are', 'important']])]]]);""")

    def test_try_expect(self):
        source = """
            try:
                'spam'[10]
            except IndexError:
                pass"""
        self.assertTranslation(source, '''try {
  """spam"""[10];
}
catch (IndexError) {
}''')

        source = """
            try:
                'spam'[10]
            except IndexError as exc:
                sys.stdout.write(exc)"""
        self.assertTranslation(source, '''try {
  """spam"""[10];
}
catch (IndexError as exc) {
  sys.stdout.write(exc);
}''')

        source = """
            try:
                'spam'[10]
            except IndexError as exc:
                sys.stdout.write(exc)
            else:
                pass
            finally:
                pass"""
        self.assertTranslation(source, '''try {
  """spam"""[10];
}
catch (IndexError as exc) {
  sys.stdout.write(exc);
}
else {
}
finally {
}''')

        source = """
            try:
                size = len(iterable)
            except (TypeError, AttributeError):
                pass
            else:
                if n >= size:
                    return sorted(iterable, key=key, reverse=True)[:n]"""
        self.assertTranslation(source, '''try {
  const size = (iterable).length;
}
catch ([TypeError, AttributeError]) {
}
else {
  if (n >= size) {
    return sorted(iterable, key=key, reverse=true).slice(0, n);
  }
}''')

    def test_del_statement(self):
        source = "del l[0]"
        self.assertTranslation(source, 'delete l[0];')
        source = "del obj.x"
        self.assertTranslation(source, 'delete obj.x;')

    def test_arguments(self):
        source = """
            j = [1, 2, 3]


            def test(a1, a2, b1=j, b2='123', b3={}, b4=[]):
                pass"""
        self.assertTranslation(source, '''const j = [1, 2, 3];


function test(a1, a2, b1=j, b2='123', b3=new Map(), b4=[]) {
}''')

    @unittest.skipUnless(sys.version_info >= (3, 8, 0, "alpha", 4),
                         "positional only arguments introduced in Python 3.8")
    def test_positional_only_arguments(self):
        source = """
        def test(a, b, /, c, *, d, **kwargs):
            pass


        def test(a=3, b=4, /, c=7):
            pass


        def test(a, b=4, /, c=8, d=9):
            pass
        """
        self.assertTranslation(source, '''\
function test(a, b, /, c, *, d, **kwargs) {
}


function test(a=3, b=4, /, c=7) {
}


function test(a, b=4, /, c=8, d=9) {
}''')

    def test_attribute(self):
        self.assertTranslation("x.foo", 'x.foo;')
        self.assertTranslation("(5).foo", '(5).foo;')

    def test_multiple_call_unpackings(self):
        source = """
            my_function(*[1], *[2], **{'three': 3}, **{'four': 'four'})"""
        self.assertTranslation(source, '''\
my_function(*[1], *[2], **new Map([['three', 3]]), **new Map([['four',
    'four']]));''')

    def test_right_hand_side_dictionary_unpacking(self):
        source = """
            our_dict = {'a': 1, **{'b': 2, 'c': 3}}"""
        self.assertTranslation(source, '''\
const our_dict = new Map([['a', 1], **new Map([['b', 2], ['c', 3]])]);''')

    def test_dictionary_unpacking_parens(self):
        self.assertTranslation("f(**x)", 'f(**x);')
        self.assertTranslation("{**x}", 'new Map([**x]);')
        self.assertTranslation("f(**([] or 5))", 'f(**([] || 5));')
        self.assertTranslation("{**([] or 5)}", 'new Map([**([] || 5)]);')

    def test_async_def_with_for(self):
        source = """
            async def read_data(db):
                async with connect(db) as db_cxn:
                    data = await db_cxn.fetch('SELECT foo FROM bar;')
                async for datum in data:
                    if quux(datum):
                        return datum"""
        self.assertTranslation(source, '''\
async function read_data(db) {
  async with (connect(db) as db_cxn) {
    const data = await db_cxn.fetch('SELECT foo FROM bar;');
  }
  async for (let datum of data) {
    if (quux(datum)) {
      return datum;
    }
  }
}''')

    def test_double_await(self):
        source = """
            async def foo():
                return await (await bar())"""
        self.assertTranslation(source, '''\
async function foo() {
  return await (await bar());
}''')

    def test_class_definition_with_starbases_and_kwargs(self):
        source = """
            class TreeFactory(*[FactoryMixin, TreeBase], **{'metaclass': Foo}):
                pass"""
        self.assertTranslation(source, '''\
class TreeFactory extends *[FactoryMixin, TreeBase], **new Map([[
    'metaclass', Foo]]) {
}''')

    def test_yield(self):
        source = "yield"
        self.assertTranslation(source, source + ';')
        source = """
        def dummy():
            yield"""
        self.assertTranslation(source, '''\
function* dummy() {
  yield;
}''')
        source = "foo((yield bar))"
        self.assertTranslation(source, source + ';')
        source = "(yield bar)()"
        self.assertTranslation(source, source + ';')
        source = "return (yield 1)"
        self.assertTranslation(source, source + ';')
        source = "return (yield from sam())"
        self.assertTranslation(source, source + ';')
        source = "((yield a) for b in c)"
        self.assertTranslation(source, '[(yield a) for b in c];')
        source = "[(yield)]"
        self.assertTranslation(source, source + ';')
        source = "if (yield): pass"
        self.assertTranslation(source, '''if ((yield)) {
}''')
        source = "if (yield from foo): pass"
        self.assertTranslation(source, '''if ((yield from foo)) {
}''')
        source = "(yield from (a, b))"
        self.assertTranslation(source, 'yield from [a, b];')
        source = "yield from sam()"
        self.assertTranslation(source, source + ';')

    def test_with(self):
        source = """
            with foo:
                pass
        """
        self.assertTranslation(source, '''\
with (foo) {
}''')
        source = """
            with foo as bar:
                pass
        """
        self.assertTranslation(source, '''\
with (foo as bar) {
}''')
        source = """
            with foo as bar, mary, william as bill:
                pass
        """
        self.assertTranslation(source, '''\
with (foo as bar, mary, william as bill) {
}''')

    def test_complex(self):
        source = """
            (3) + (4j) + (1+2j) + (1+0j)
        """
        self.assertTranslation(source, '3 + 4.0j + (1 + 2.0j) + (1 + 0.0j);')

    def test_inf(self):
        source = """
            (1e1000) + (-1e1000) + (1e1000j) + (-1e1000j)
        """
        self.assertTranslation(
            source, '1e1000 + -1e1000 + 1e1000j + -1e1000j;')
        # We special case infinities in code_gen. So we will
        # return the same AST construction but it won't
        # roundtrip to 'source'. See the SourceGenerator.visit_Num
        # method for details. (#82)
        source = 'a = 1e400'
        self.assertTranslation(source, 'const a = 1e1000;')

    def test_unary(self):
        source = """
            -(1) + ~(2) + +(3)
        """
        self.assertTranslation(source, '-1 + ~2 + +3;')

    def test_pow(self):
        source = """
            (-2) ** (-3)
        """
        self.assertTranslation(source, '(-2) ** -3;')
        source = """
            (+2) ** (+3)
        """
        self.assertTranslation(source, '(+2) ** +3;')
        source = """
            2 ** 3 ** 4
        """
        self.assertTranslation(source, '2 ** 3 ** 4;')
        source = """
            -2 ** -3
        """
        self.assertTranslation(source, '-2 ** -3;')
        source = """
            -2 ** -3 ** -4
        """
        self.assertTranslation(source, '-2 ** -3 ** -4;')
        source = """
            -((-1) ** other._sign)
            (-1) ** self._sign
        """
        self.assertTranslation(source, '''\
-(-1) ** other._sign;
(-1) ** self._sign;''')

    def test_comprehension(self):
        source = """
            ((x,y) for x,y in zip(a,b) if a)
        """
        self.assertTranslation(
            source, '[[x, y] for [x, y] in zip(a, b) if a];')
        source = """
            fields = [(a, _format(b)) for (a, b) in iter_fields(node) if a]
        """
        self.assertTranslation(source, '''\
const fields = [[a, _format(b)] for [a, b] in iter_fields(node) if a];''')
        source = """
            ra = np.fromiter(((i * 3, i * 2) for i in range(10)),
                                n, dtype='i8,f8')
        """
        self.assertTranslation(source, '''\
const ra = np.fromiter([[i * 3, i * 2] for i in range(10)], n, dtype='i8,f8');''')

    def test_async_comprehension(self):
        source = """
            async def f():
                [(await x) async for x in y]
                [(await i) for i in b if await c]
                (await x async for x in y)
                {i for i in b async for i in a if await i for b in i}
        """
        self.assertTranslation(source, '''\
async function f() {
  let i, x;
  [(await x) async for x in y];
  [(await i) for i in b if await c];
  [(await x) async for x in y];
  new Set(i for i in b async for i in a if await i for b in i);
}''')

    def test_tuple_corner_cases(self):
        source = """
            a = ()
        """
        self.assertTranslation(source, 'const a = [];')
        source = """
            assert (a, b), (c, d)
        """
        self.assertTranslation(source, 'console.assert([a, b], [c, d]);')
        source = """
            return UUID(fields=(time_low, time_mid, time_hi_version,
                  clock_seq_hi_variant, clock_seq_low, node), version=1)
        """
        self.assertTranslation(source, '''\
return UUID(fields=[time_low, time_mid, time_hi_version,
    clock_seq_hi_variant, clock_seq_low, node], version=1);''')
        source = """
            raise(os.error, ('multiple errors:', errors))
        """
        self.assertTranslation(source, '''\
throw [os.error, ['multiple errors:', errors]];''')
        source = """
            exec(expr, global_dict, local_dict)
        """
        self.assertTranslation(source, '''\
exec(expr, global_dict, local_dict);''')
        source = """
            with (a, b) as (c, d):
                pass
        """
        self.assertTranslation(source, '''\
with ([a, b] as [c, d]) {
}''')
        source = """
            with (a, b) as (c, d), (e,f) as (h,g):
                pass
        """
        self.assertTranslation(source, '''\
with ([a, b] as [c, d], [e, f] as [h, g]) {
}''')
        source = """
            Pxx[..., (0,-1)] = xft[..., (0,-1)]**2
        """
        self.assertTranslation(source, '''\
Pxx[..., [0, -1]] = xft[..., [0, -1]] ** 2;''')
        source = """
            responses = {
                v: (v.phrase, v.description)
                for v in HTTPStatus.__members__.values()
            }
        """
        self.assertTranslation(source, '''\
const responses = new Map([v, [v.phrase, v.description]] for v in
    HTTPStatus.__members__.values());''')

    def test_output_formatting(self):
        source = """
            __all__ = ['ArgumentParser', 'ArgumentError', 'ArgumentTypeError',
                'FileType', 'HelpFormatter', 'ArgumentDefaultsHelpFormatter',
                'RawDescriptionHelpFormatter', 'RawTextHelpFormatter', 'Namespace',
                'Action', 'ONE_OR_MORE', 'OPTIONAL', 'PARSER', 'REMAINDER', 'SUPPRESS',
                'ZERO_OR_MORE']
        """  # NOQA
        self.maxDiff = 2000
        self.assertTranslation(source, '''\
const __all__ = ['ArgumentParser', 'ArgumentError', 'ArgumentTypeError',
    'FileType', 'HelpFormatter', 'ArgumentDefaultsHelpFormatter',
    'RawDescriptionHelpFormatter', 'RawTextHelpFormatter', 'Namespace',
    'Action', 'ONE_OR_MORE', 'OPTIONAL', 'PARSER', 'REMAINDER', 'SUPPRESS',
    'ZERO_OR_MORE'];''')

    def test_elif(self):
        source = """
            if a:
                b
            elif c:
                d
            elif e:
                f
            else:
                g
        """
        self.assertTranslation(source, '''\
if (a) {
  b;
}
else if (c) {
  d;
}
else if (e) {
  f;
}
else {
  g;
}''')

    def test_elif_fold(self):
        """Test the elif code greedily folds."""
        source = """
            if a:
                b
            elif c:
                d
            else:
                if e:
                    f
        """
        expected = '''\
if (a) {
  b;
}
else if (c) {
  d;
}
else if (e) {
  f;
}'''
        self.assertTranslation(source, expected)
        source = """
            if a:
                b
            else:
                if c:
                    d
                else:
                    if e:
                        f
        """
        self.assertTranslation(source, expected)

    def test_fstrings(self):
        source = """
        x = f'{x}'
        x = f'{x.y}'
        x = f'{int(x)}'
        x = f'a{b:c}d'
        x = f'a{b!s:c{d}e}f'
        x = f'{x + y}'
        x = f'""'
        x = f'"\\''
        """
        self.assertTranslation(source, '''\
x = `${ x }`;
x = `${ x.y }`;
x = `${ int(x) }`;
x = `a${ b:c }d`;
x = `a${ b!s:c${ d }e }f`;
x = `${ x + y }`;
x = `""`;
x = `"\\'`;''')
        source = """
        a_really_long_line_will_probably_break_things = (
            f'a{b!s:c{d}e}fghijka{b!s:c{d}e}a{b!s:c{d}e}a{b!s:c{d}e}')
        """
        self.assertTranslation(source, '''\
const a_really_long_line_will_probably_break_things = (
    `a${ b!s:c${ d }e }fghijka${ b!s:c${ d }e }a${ b!s:c${ d }e }a${ b!s:c${ d }e }`
    ;)''')
        source = """
        return f"functools.{qualname}({', '.join(args)})"
        """
        self.assertTranslation(source, '''\
return `functools.${ qualname }(${ ', '.join(args) })`;''')

    def test_annassign(self):
        source = """
            a: int
            (a): int
            a.b: int
            (a.b): int
            b: Tuple[int, str, ...]
            c.d[e].f: Any
            q: 3 = (1, 2, 3)
            t: Tuple[int, ...] = (1, 2, 3)
            some_list: List[int] = []
            (a): int = 0
            a:int = 0
            (a.b): int = 0
            a.b: int = 0
        """
        self.assertTranslation(source, '''\
a: int;
(a): int;
a.b: int;
a.b: int;
b: Tuple[int, str, ...];
c.d[e].f: Any;
q: 3 = [1, 2, 3];
t: Tuple[int, ...] = [1, 2, 3];
some_list: List[int] = [];
(a): int = 0;
a: int = 0;
a.b: int = 0;
a.b: int = 0;''')

    @unittest.skipUnless(sys.version_info >= (3, 6),
                         "typing and annotated assignment was introduced in "
                         "Python 3.6")
    def test_function_typing(self):
        source = canonical("""
        def foo(x : int) ->str:
            i : str = '3'
            return i
        """)
        self.assertTranslation(source, '''\
function foo(x: int) -> str {
  i: str = '3';
  return i;
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_sequence(self):
        source = canonical("""
            match command.split():
                case ['quit']:
                    ...
                # sequence pattern
                case [1 | 2]:
                    ...
                # group pattern
                case (1 | 2):
                    ...
        """)
        self.assertTranslation(source, '''\
switch (command.split()) {
  case ['quit']: {
    ...;
  }
  case [1 | 2]: {
    ...;
  }
  case 1 | 2: {
    ...;
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_sequence_brackets(self):
        # There is no way to tell if brackets or parentheses were used
        # from the AST. Syntactically they are identical.
        source = canonical("""
            match point:
                case (Point(x1, y1), Point(x2, y2) as p2):
                    ...
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    ...

        """)
        self.assertTranslation(source, '''\
switch (point) {
  case [Point(x1, y1), Point(x2, y2) as p2]: {
    ...;
  }
  case [Point(x1, y1), Point(x2, y2) as p2]: {
    ...;
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_singleton(self):
        source = canonical("""
            match x:
                case 1:
                    print('Goodbye!')
                    quit_game()
        """)
        self.assertTranslation(source, '''\
switch (x) {
  case 1: {
    console.log('Goodbye!');
    quit_game();
  }
}''')


    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_star(self):
        source = canonical("""
            match x:
                case [1, 2, *rest]:
                    print('Goodbye!')
                    quit_game()
                case [*_]:
                    return 'seq'
        """)
        self.assertTranslation(source, '''\
switch (x) {
  case [1, 2, *rest]: {
    console.log('Goodbye!');
    quit_game();
  }
  case [*_]: {
    return 'seq';
  }
}''')


    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_mapping(self):
        source = canonical("""
            match x:
                case {'text': message, 'color': c, **rest}:
                    pass
                case {1: _, 2: _}:
                    print('You won!')
                    win_game()
                case {**rest}:
                    print('You Lose!')
                    lose_game()
        """)
        self.assertTranslation(source, '''\
switch (x) {
  case {'text': message, 'color': c, **rest}: {
  }
  case {1: _, 2: _}: {
    console.log('You won!');
    win_game();
  }
  case {**rest}: {
    console.log('You Lose!');
    lose_game();
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_class(self):
        source = canonical("""
            match point:
                case Point(x=0, y=0):
                    print('Origin')
                case Point(x=0, y=y):
                    print(f'Y={y}')
                case Point(x=x, y=0):
                    print(f'X={x}')
                case Point(1, y=1):
                    print('1, y=1')
                case Point():
                    print('Somewhere else')
                case A.B.C.D:
                    ...
                case _:
                    print('Not a point')
        """)
        self.assertTranslation(source, '''\
switch (point) {
  case Point(x=0, y=0): {
    console.log('Origin');
  }
  case Point(x=0, y=y): {
    console.log(`Y=${ y }`);
  }
  case Point(x=x, y=0): {
    console.log(`X=${ x }`);
  }
  case Point(1, y=1): {
    console.log('1, y=1');
  }
  case Point(): {
    console.log('Somewhere else');
  }
  case A.B.C.D: {
    ...;
  }
  case _: {
    console.log('Not a point');
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_guard(self):
        source = canonical("""
            match point:
                case Point(x, y) if x == y:
                    print(f'Y=X at {x}')
                case Point(x, y) if x in (1, 2, 3):
                    print(f'Not on the diagonal')
                case Point(x, y) if (x := x[:0]):
                    ...

        """)
        self.assertTranslation(source, '''\
switch (point) {
  case Point(x, y) if x === y: {
    console.log(`Y=X at ${ x }`);
  }
  case Point(x, y) if x in [1, 2, 3]: {
    console.log(`Not on the diagonal`);
  }
  case Point(x, y) if (x := x.slice(0, 0)): {
    ...;
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_capture(self):
        # For now there is no way to check if there were parentheses around
        # pattern or not, syntactically they are identical
        source = canonical("""
            match point:
                case [Point(x1, y1), Point(x2, y2) as p2]:
                    print('p2')
                case (0 as z) | (1 as z) | (2 as z):
                    ...

        """)
        self.assertTranslation(source, '''\
switch (point) {
  case [Point(x1, y1), Point(x2, y2) as p2]: {
    console.log('p2');
  }
  case 0 as z | 1 as z | 2 as z: {
    ...;
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_or(self):
        source = canonical("""
            match point:
                case [x] | y:
                    ...
                case [x, y] | [z]:
                    ...
                case [x] as y:
                    ...
                case {0: [1, 2, {}] | True} | {1: [[]]} | {0: [1, 2, {}]} | [] | 'X' | {}:
                    ...
        """)
        self.assertTranslation(source, '''\
switch (point) {
  case [x] | y: {
    ...;
  }
  case [x, y] | [z]: {
    ...;
  }
  case [x] as y: {
    ...;
  }
  case {0: [1, 2, {}] | True} | {1: [[]]} | {0: [1, 2, {}]} | [] | 'X' | {}: {
    ...;
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_nested(self):
        source = canonical("""
            match match:
                case case:
                    match match:
                        case case:
                            pass
        """)
        self.assertTranslation(source, '''\
switch (match) {
  case case: {
    switch (match) {
      case case: {
      }
    }
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_call(self):
        source = canonical("""
            match Seq():
                case bool(z):
                    y = 0
            match [match.group('grade'), match.group('material')]:
                case ['MD' | 'HD', 'SS' as code]:
                    print('You will get here')
        """)
        self.assertTranslation(source, '''\
switch (Seq()) {
  case bool(z): {
    const y = 0;
  }
}
switch ([match.group('grade'), match.group('material')]) {
  case ['MD' | 'HD', 'SS' as code]: {
    console.log('You will get here');
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 10, 0),
                         "match statement introduced in Python 3.10")
    def test_match_num(self):
        source = canonical("""
            match 3:
                case 0 | 1 | 2 | 3:
                    1

        """)
        self.assertTranslation(source, '''\
switch (3) {
  case 0 | 1 | 2 | 3: {
    1;
  }
}''')

    def test_unicode_literals(self):
        source = """
        from __future__ import (print_function, unicode_literals)
        x = b'abc'
        y = u'abc'
        """
        self.assertTranslation(source, '''\
import { print_function, unicode_literals } from "__future__";
const x = b'abc';
const y = u'abc';''')

    def test_slicing(self):
        source = """
            x[1,2]
            x[...,...]
            x[1,...]
            x[...,3]
            x[:,:]
            x[:,]
            x[1,:]
            x[:,2]
            x[1:2,]
            x[3:4,...]
            x[5:6,7:8]
            x[1:2,3:4]
            x[5:6:7,]
            x[1:2:-3,]
            x[4:5:6,...]
            x[7:8:-9,...]
            x[1:2:3,4:5]
            x[6:7:-8,9:0]
            x[...,1:2]
            x[1:2,3:4]
            x[...,1:2:3]
            x[...,4:5:-6]
            x[1:2,3:4:5]
            x[1:2,3:4:-5]
        """
        self.assertTranslation(source, '''\
x[1, 2];
x[..., ...];
x[1, ...];
x[..., 3];
x[.slice(0, ), .slice(0, )];
x[.slice(0, )];
x[1, .slice(0, )];
x[.slice(0, ), 2];
x[.slice(1, 2)];
x[.slice(3, 4), ...];
x[.slice(5, 6), .slice(7, 8)];
x[.slice(1, 2), .slice(3, 4)];
x[.slice(5, 6, 7)];
x[.slice(1, 2, -3)];
x[.slice(4, 5, 6), ...];
x[.slice(7, 8, -9), ...];
x[.slice(1, 2, 3), .slice(4, 5)];
x[.slice(6, 7, -8), .slice(9, 0)];
x[..., .slice(1, 2)];
x[.slice(1, 2), .slice(3, 4)];
x[..., .slice(1, 2, 3)];
x[..., .slice(4, 5, -6)];
x[.slice(1, 2), .slice(3, 4, 5)];
x[.slice(1, 2), .slice(3, 4, -5)];''')

    def test_non_string_leakage(self):
        source = '''
        tar_compression = {'gzip': 'gz', None: ''}
        '''
        self.assertTranslation(source, '''\
const tar_compression = new Map([['gzip', 'gz'], [null, '']]);''')

    def test_fstring_trailing_newline(self):
        source = '''
        x = f"""{host}\n\t{port}\n"""
        '''
        self.assertTranslation(source, '''\
const x = `${ host }\n\t${ port }\n`;''')
        source = '''
        if 1:
            x = f'{host}\\n\\t{port}\\n'
        '''
        self.assertTranslation(source, '''\
if (1) {
  const x = `${ host }\\n\\t${ port }\\n`;
}''')

    def test_fstring_escaped_braces(self):
        source = '''
        x = f'{{hello world}}'
        '''
        self.assertTranslation(source, 'const x = `{hello world}`;')
        source = '''
        x = f'{f.name}={{self.{f.name}!r}}'
        '''
        self.assertTranslation(source, '''\
const x = `${ f.name }={self.${ f.name }!r}`;''')

    @unittest.skipUnless(sys.version_info >= (3, 8, 0, "alpha", 4),
                         "f-string debugging introduced in Python 3.8")
    def test_fstring_debugging(self):
        source = """
        x = f'{5=}'
        y = f'{5=!r}'
        z = f'{3*x+15=}'
        f'{x=:}'
        f'{x=:.2f}'
        f'alpha α {pi=} ω omega'
        """
        self.assertTranslation(source, '''\
const x = `5=${ 5!r }`;
const y = `5=${ 5!r }`;
const z = `3*x+15=${ 3 * x + 15!r }`;
`x=${ x: }`;
`x=${ x:.2f }`;
`alpha α pi=${ pi!r } ω omega`;''')

    def test_docstring_global(self):
        source = '''
        SPAM = 42
        """
        docstring
        """
        '''
        self.assertTranslation(source, '''\
const SPAM = 42;
"""
docstring
""";''')

    def test_docstring_function(self):
        source = '''
        def f(arg):
            """
            docstring
            """
            return 3
        '''
        self.assertTranslation(source, '''\
/*
 * docstring
 */
function f(arg) {
  return 3;
}''')
        source = '''
        def f(arg):
            """docstring1

            docstring2
            docstring3
            """
            return 3
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 *
 * docstring2
 * docstring3
 */
function f(arg) {
  return 3;
}''')

    def test_docstring_class(self):
        source = '''
        class Class:
            """
            docstring
            """
            pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring
 */
class Class {
}''')
        source = '''
        class Class:
            """docstring1

            docstring2
            docstring3
            """
            pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 *
 * docstring2
 * docstring3
 */
class Class {
}''')

    def test_docstring_class_variable(self):
        source = '''
        class Class:
            SPAM = 42
            """
            docstring
            """
            pass
        '''
        self.assertTranslation(source, '''\
class Class {
  static SPAM = 42;
  """
    docstring
    """;
}''')

    def test_docstring_method(self):
        source = '''
        class Class:

            def f(self, arg):
                """
                docstring
                """
                return 3
        '''
        self.assertTranslation(source, '''\
class Class {

  /*
   * docstring
   */
  f(arg) {
    return 3;
  }
}''')
        source = '''
        class Class:

            def f(self, arg):
                """docstring1

                docstring2
                docstring3
                """
                return 3
        '''
        self.assertTranslation(source, '''\
class Class {

  /*
   * docstring1
   *
   * docstring2
   * docstring3
   */
  f(arg) {
    return 3;
  }
}''')

    def test_docstring_module(self):
        source = '''
        """
        docstring1
        """


        class Class:

            def f(arg):
                pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 */


class Class {

  f(arg) {
  }
}''')
        source = '''
        """docstring1

        docstring2
        docstring3
        """


        class Class:

            def f(arg):
                pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 *
 * docstring2
 * docstring3
 */


class Class {

  f(arg) {
  }
}''')

    def test_docstring_multiple(self):
        source = '''\
        """
        docstring1
        """
        SPAM = 42
        """
        docstring
        """


        class Class:
            """
            docstring
            """
            SPAM = 42
            """
            docstring
            """

            def f(arg):
                """
                docstring
                """
                pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 */
SPAM = 42;
"""
docstring
""";


/*
 * docstring
 */
class Class {
  SPAM = 42;
  """
    docstring
    """;

  /*
   * docstring
   */
  f(arg) {
  }
}''')
        source = '''\
        """docstring1

        docstring2
        docstring3
        """
        SPAM = 42
        """docstring1

        docstring2
        docstring3
        """


        class Class:
            """docstring1

            docstring2
            docstring3
            """
            SPAM = 42
            """docstring1

            docstring2
            docstring3
            """

            def f(arg):
                """docstring1

                docstring2
                docstring3
                """
                pass
        '''
        self.assertTranslation(source, '''\
/*
 * docstring1
 *
 * docstring2
 * docstring3
 */
SPAM = 42;
"""docstring1

docstring2
docstring3
""";


/*
 * docstring1
 *
 * docstring2
 * docstring3
 */
class Class {
  SPAM = 42;
  """docstring1

    docstring2
    docstring3
    """;

  /*
   * docstring1
   *
   * docstring2
   * docstring3
   */
  f(arg) {
  }
}''')

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                         "type parameter introduced in Python 3.12")
    def test_type_parameter_function(self):
        source = '''
        def f[T](arg: T) -> T:
            return arg


        def f[*V](*args: *V) -> tuple[*V,]:
            return args


        def f[**P](*args: P.args, **kwargs: P.kwargs):
            pass
        '''
        self.assertTranslation(source, '''\
function f[T](arg: T) -> T {
  return arg;
}


function f[*V](*args: *V) -> tuple[*V] {
  return args;
}


function f[**P](*args: P.args, **kwargs: P.kwargs) {
}''')

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                            "type parameter introduced in Python 3.12")
    def test_type_parameter_class(self):
        source = '''
        class Class[T]:
            pass


        class Class[*V]:
            pass


        class Class[**P]:
            pass
        '''
        self.assertTranslation(source, '''\
class Class[T] {
}


class Class[*V] {
}


class Class[**P] {
}''')

    @unittest.skipUnless(sys.version_info >= (3, 12, 0),
                            "type alias statement introduced in Python 3.12")
    def test_type_alias(self):
        source = '''
        type A = int
        type B[T] = T
        type C[*V] = tuple[*V,]
        '''
        self.assertTranslation(source, '''\
type A = int
type B[T] = T
type C[*V] = tuple[*V]''')

    def test_built_in(self):
        """Test replacing Python built-ins with JavaScript equivalents."""
        source = '''
        abs(x)
        all(iterable)
        any(iterable)
        len(s)
        max(iterable)
        min(iterable)
        pow(base, exp)
        print('foobar')
        reversed(seq)
        round(number)
        '''
        self.assertTranslation(source, '''\
Math.abs(x);
(iterable).every((e) => Boolean(e));
(iterable).some((e) => Boolean(e));
(s).length;
Math.max(iterable);
Math.min(iterable);
Math.pow(base, exp);
console.log('foobar');
(seq).slice().reverse();
Math.round(number);''')
        for python, javascript in JavaScriptGenerator.BUILTIN_REPLACEMENT_MAP.items():
            if javascript.startswith('.'):
                self.assertTranslation(python + '(arg)', '(arg)' + javascript + ';')
            else:
                self.assertTranslation(python + '(arg)', javascript + '(arg);')

    def test_operator(self):
        """Test operator symbols."""
        source = '''
        if a or b:
            pass
        elif c and d:
            pass
        elif not e:
            pass

        if f is None:
            pass
        elif g is not None:
            pass

        if h in ():
            pass
        else:
            pass
        '''
        self.assertTranslation(source, '''\
if (a || b) {
}
else if (c && d) {
}
else if (!e) {
}
if (f == null) {
}
else if (g != null) {
}
if (h in []) {
}
else {
}''')

    def test_floor_div(self):
        """Test floor division."""
        self.assertTranslation('WIDTH // 2', 'Math.floor(WIDTH / 2);')
        self.assertTranslation('seconds // 60', 'Math.floor(seconds / 60);')

    def test_function(self):
        """Test a simple function definition."""
        source = '''
        def draw():
            screen.clear()
            block.draw()
        '''
        self.assertTranslation(source, '''\
function draw() {
  screen.clear();
  block.draw();
}''')

    def test_hoisting(self):
        """Test variable declarations are hoisted in a function."""
        source = '''
        def foobar(baz):
            a = 42
            baz = 'spam'
            c = d
            c = e
            baz = 'maps'
        '''
        self.assertTranslation(source, '''\
function foobar(baz) {
  let baz, c;
  const a = 42;
  baz = 'spam';
  c = d;
  c = e;
  baz = 'maps';
}''')
        # Unfortunately, my implementation includes the target of For loop
        source = '''
        def foobar(baz):
            for f in [a, b, c]:
                pass
            for f in baz:
                pass
        '''
        self.assertTranslation(source, '''\
function foobar(baz) {
  let f;
  for (let f of [a, b, c]) {
  }
  for (let f of baz) {
  }
}''')

    def test_method_declaration(self):
        """Test "function" keyword and self are dropped for methods."""
        source = '''
        class Class:
            def __init__(self):
                self.foobar = 'baz'

            def method(self, a, b, c):
                self.foobar = a
                def method_function(d, e, f):
                    pass
                self.foobar = b
        '''
        self.assertTranslation(source, '''\
class Class {

  constructor() {
    this.foobar = 'baz';
  }

  method(a, b, c) {
    this.foobar = a;

    function method_function(d, e, f) {
    }
    this.foobar = b;
  }
}''')

    def test_class_instantiation(self):
        """Test "new" keyword is used to instantiate a class."""
        source = '''
        class Class:
            pass

        a = Class()
        '''
        self.assertTranslation(source, '''\
class Class {
}


const a = new Class();''')

    def test_loop(self):
        """Test translations of various loops."""
        source = '''
        for element in spam:
            pass

        for element in []:
            pass

        for element in [1, 2, 3]:
            return

        while True:
            break

        for i in range(42):
            continue

        for i in range(1, 10):
            pass

        for i in range(1, 100, 10):
            pass

        for i in range(2, 4, foobar):
            pass

        for i in range(10, 1):
            pass

        for i in range(100, 1, 10):
            pass

        for i in range(10, 1, -1):
            pass

        for i in range(100, 1, -10):
            pass

        for i in range(4, 2, -foobar):
            pass

        for i in range(len(a)):
            pass

        for i in range(1, len(a)):
            pass

        for i in range(1, len(a), 2):
            pass
        '''
        self.assertTranslation(source, '''\
for (let element of spam) {
}
for (let element of []) {
}
for (let element of [1, 2, 3]) {
  return;
}
while (true) {
  break;
}
for (let i = 0; i < 42; i++) {
  continue;
}
for (let i = 1; i < 10; i++) {
}
for (let i = 1; i < 100; i += 10) {
}
for (let i = 2; i < 4; i += foobar) {
}
for (let i = 10; i < 1; i++) {
}
for (let i = 100; i < 1; i += 10) {
}
for (let i = 10; i > 1; i--) {
}
for (let i = 100; i > 1; i += -10) {
}
for (let i = 4; i > 2; i += -foobar) {
}
for (let i = 0; i < (a).length; i++) {
}
for (let i = 1; i < (a).length; i++) {
}
for (let i = 1; i < (a).length; i += 2) {
}''')

    def test_set(self):
        """Test creating a set."""
        self.assertTranslation("{'jack', 'sjoerd'}",
                               "new Set(['jack', 'sjoerd']);")
        self.assertTranslation('set()', 'new Set();')
        self.assertTranslation("set('foobar')", "new Set('foobar');")
        self.assertTranslation("set(['a', 'b', 'foo'])",
                               "new Set(['a', 'b', 'foo']);")
        # JavaScript does not have a frozenset so the translation is the same
        self.assertTranslation('frozenset()', 'new Set();')
        self.assertTranslation("frozenset('foobar')", "new Set('foobar');")
        self.assertTranslation("frozenset(['a', 'b', 'foo'])",
                               "new Set(['a', 'b', 'foo']);")

    def test_lambda(self):
        """Test lambda expressions."""
        self.assertTranslation('lambda a, b: a + b', '(a, b) => (a + b);')
        self.assertTranslation('lambda x: x + n', '(x) => (x + n);')
        self.assertTranslation('lambda pair: pair[1]',
                               '(pair) => (pair[1]);')

    def test_if_expression(self):
        """Test if expressions."""
        self.assertTranslation('1 if 2 else 3', '(2) ? 1 : 3;')
        self.assertTranslation("',' if trailing else ''",
                               "(trailing) ? ',' : '';")
        self.assertTranslation(
            's.image = "bab"+("s" if s.life > 0 and s.time0 > 0 else str(state.pc1>>4&1))',
            '''s.image = 'bab' + ((s.life > 0 && s.time0 > 0) ? 's' : str(state.pc1 >> 4 & 1)
    );''')


if __name__ == '__main__':
    import argparse
    import os.path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '-c', '--count', action='store_true',
        help='print details parsed from the Python code')
    parser.add_argument(
        '-d', '--dump', action='store_true',
        help='dump the abstract syntax tree')
    parser.add_argument(
        '-i', '--indent', type=int, default=2,
        help='integer number of spaces to indent (default: %(default)s spaces)')
    parser.add_argument(
        '-l', '--line', action='store_true',
        help='add line information')
    parser.add_argument(
        'path', nargs='?', default='',
        help='path to the Python file')
    args = parser.parse_args()

    if os.path.isfile(args.path):
        filename = os.path.basename(args.path)

        with open(args.path, 'r', encoding='utf-8') as f:
            source = f.read()
        node_tree = ast.parse(source, filename)
        if args.count:
            visitor = JavaScriptGenerator(' ' * args.indent, args.line)
            visitor.visit(node_tree)
            print(sorted(visitor.class_names))
            print(visitor.variable_counter)
        elif args.dump:
            print(ast.dump(node_tree, indent=args.indent))
        else:
            print(to_source(node_tree, ' ' * args.indent, args.line,
                            JavaScriptGenerator))
    else:
        tests = [
            unittest.defaultTestLoader.loadTestsFromTestCase(CodegenTestCase),
            unittest.defaultTestLoader.loadTestsFromTestCase(GetSymbolTestCase),
            unittest.defaultTestLoader.loadTestsFromTestCase(PublicAPITestCase),
            unittest.defaultTestLoader.loadTestsFromTestCase(SourceReprTestCase),
            unittest.defaultTestLoader.loadTestsFromTestCase(JavaScriptTestCase)
        ]
        unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(tests))
