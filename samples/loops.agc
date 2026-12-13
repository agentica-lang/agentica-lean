## Small functions with bounded loops: the translator writes them to `Agentica/Samples/Loops.lean`, and the
## differential test runs both. They check how `for`, `next`, `break`, `return` in a loop and new values of a local
## are translated.

## The sum of `from...to`; it halts when the sum overflows.
def sum_range(from: Int, to: Int) -> Int
  total = 0
  for i in from...to
    total = total + i
  end

  total
end

## How many even values of `0..n` come before `limit` of them are counted.
def count_even(limit: Int, n: Int) -> Int
  count = 0
  for i in 0..n
    next if i.bit_and(1) == 1
    break if count >= limit
    count = count + 1
  end

  count
end

## The first `16 * i + j` with `i + j` above `bound`, for `i` and `j` in `0...n`.
def first_above(n: Int, bound: Int) -> Result[Int]
  for i in 0...n
    for j in 0...n
      return ok(i.shift_left(4).bit_or(j)) if i + j > bound
    end
  end

  error("none above #{bound}")
end

## `start + 1`, an error for a negative `start`.
def step(start: Int) -> Result[Int]
  return error("negative #{start}") if start < 0

  ok(start + 1)
end

## `n + 1` steps of `step` from `start`.
def walk(start: Int, n: Int) -> Result[Int]
  at = start
  for _ in 0..n
    at = try step(at)
  end

  ok(at)
end

## The running sums of `xs`; it halts when a sum overflows.
def prefix_sums(xs: List[Int]) -> List[Int]
  sums: List[Int] = []
  total = 0
  for x in xs
    total = total + x
    sums = sums.push(total)
  end

  sums
end

## The first index of `x` in `xs`, or -1.
def index_of(xs: List[Int], x: Int) -> Int
  for i in 0...xs.size
    return i if xs[i] == x
  end

  -1
end

## The items of `xs` without repeats, the last new one first.
def unique_reversed(xs: List[Int]) -> List[Int]
  seen: List[Int] = []
  for x in xs
    next if seen.include?(x)
    seen = seen.push(x)
  end

  seen.reverse
end

## `xs` with item `i` one more; it halts for an index outside `xs`.
def bump(xs: List[Int], i: Int) -> List[Int] = xs.set(i, xs[i] + 1)

## How many values `a..b` has; the counter stops at `b`, even at the top of `Int`.
def count_inclusive(a: Int, b: Int) -> Int
  count = 0
  for _ in a..b
    count = count + 1
  end

  count
end

## `n` steps of `0...n`: `n` grows by `k` in the loop, which does not move its end.
def grow(n: Int, k: Int) -> Int
  steps = 0
  for _ in 0...n
    n = n + k
    steps = steps + 1
  end

  steps
end

## `xs` then its items again: a new `xs` in the loop does not change what it walks.
def twice(xs: List[Int]) -> List[Int]
  for x in xs
    xs = xs.push(x)
  end

  xs
end

## The pairs `i`, `j` of `0...n` with `j` up to the first that makes `i + j` above `bound`.
def pairs_to(n: Int, bound: Int) -> Int
  count = 0
  for i in 0...n
    for j in 0...n
      count = count + 1
      break if i + j > bound
    end
  end

  count
end

## `walk` that starts with a `step` of its own.
def walk_from(start: Int, n: Int) -> Result[Int]
  at = try step(start)
  for _ in 0...n
    at = try step(at)
  end

  ok(at)
end

## A law: the sum of an empty range is 0. It returns a `Bool` and is pure, so the
## translator writes its proposition; it is true for every `a`, and
## `Agentica/Samples/Loops/Proofs/SumEmptyRange.lean` proves it.
def sum_empty_range(a: Int) -> Bool = sum_range(a, a) == 0

## Whether `n` is one of the small divisors of 10: the precondition of `ten_div_mul`.
def small_divisor(n: Int) -> Bool = n == 1 or n == 2 or n == 5 or n == 10

## A law with a precondition: for a small divisor of 10, dividing 10 by `n` and
## multiplying back gives 10. The job in `translator/main.agc` lists
## `small_divisor` as its precondition, so the translator writes the implication
## from it and a witness that it can hold; both are proved in
## `Agentica/Samples/Loops/Proofs/TenDivMul.lean`. Unconditionally the property
## is false, and at `n == 0` it halts.
def ten_div_mul(n: Int) -> Bool = (10 / n) * n == 10
