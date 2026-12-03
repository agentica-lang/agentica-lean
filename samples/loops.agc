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
