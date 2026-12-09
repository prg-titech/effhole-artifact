# Tutorial

This is a tutorial for the Effhole programming language. It contains the most important concepts and syntax of the language.

## Expressions

### Basic expressions

```effhole
1 + 2 * 3               // arithmetic expressions
1 < 2                   // comparison expressions
"Hello, " ^ "world!"    // string concatenation
()                      // unit 
```

### Algebraic data types

Effhole provides tuples and variants:

```effhole
(1, "hello")             // a tuple of an integer and a string
inl 1                    // a variant value of the left injection
inr "hello"              // a variant value of the right injection
```

They can be deconstructed using pattern matching:

```effhole
(1, "hello") match {
  (x, y) => x + 1         // pattern match a tuple
}

inl 1 match {
  inl x => x + 1;         // pattern match a left injection
  inr x => 0              // pattern match a right injection
}
```
Effhole also provides built-in lists:

```effhole
1 :: 2 :: 3 :: []        // a list of integers
```

Lists can be deconstructed using pattern matching as well:

```effhole
1 :: 2 :: 3 :: [] match {
  x :: xs => x + length(xs);    // pattern match a non-empty list
  [] => 0                       // pattern match an empty list
}
```

### Function and application

Effhole is a functional programming language, and fuctions are first-class values:

```effhole
\x. x + 1                // function definition
(\x. x + 1)(5)           // function application, evaluates to 6
```

### Effect handlers

Operation calls can be invoked using `#`:

```effhole
#print("hello")   // operation call of the print operation
```

Handlers can be defined using `handler`:

```effhole
handler {
  x => (x, "");
  print(msg, k) => { k (()) match { (v, acc) => (v, msg ^ acc) } } 
};
```

To use a handler, we can wrap an expression with `with`:

```effhole
with handler {
  x => (x, "");
  print(msg, k) => { k (()) match { (v, acc) => (v, msg ^ acc) } }
} handle {
  #print("hello")
}
```

## Code blocks

A code block is a sequence of expressions or definitions separated by semicolons `;` and enclosed in curly braces `{}`. The value of a code block is the value of the last expression in the block.

```effhole
{
  val x = 1 + 2;
  val y = x * 3;
  #print("hello");
  y - 4
}   // evaluates to 5
```

## Variable definition/binding

Variables can be defined using the `val` keyword. Once a variable is defined, its value cannot be changed.

```effhole
val x = 1 + 2;   // defines a variable x with value 3
```

## Function definition

Functions can be defined simply by writing a lambda expression and assigning it to a variable:

```effhole
{
  val add = \x. \y. x + y;    // defines a function add
  add(1)(2)                   // evaluates to 3
}
```

To define a recursive function, we can use `def`:

```effhole
def factorial(n) = if n == 0 then 1 else n * factorial(n - 1);
```

The function defined by `def` is automatically curried, so it can be partially applied:

```effhole
{
  def add(x)(y) = x + y;
  val add1 = add(1);   // partially apply add to get a new function add1
  add1(2)              // evaluates to 3
}
```

## Holes

Holes are placeholders for expressions that are not yet defined. They can be used to write incomplete code and fill in the details later.

```effhole
val x = ?;    // a hole for an expression that will be defined later
```

Holes can be inserted in any expression:

```effhole
(? + 1) * 2   // a hole in an arithmetic expression
```

