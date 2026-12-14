## Functions over a struct, an enum and `Optional`: the translator writes them to `Agentica/Samples/Records.lean`,
## and the differential test runs both.

## An interval of Ints, its ends in any order.
struct Span
  low: Int
  high: Int
end

## One end of a span.
enum End
  Low
  High
end

## The span with its ends in order: unchanged when `low <= high`, else the two swapped.
def normalize(span: Span) -> Span
  return span if span.low <= span.high

  span.with(low: span.high, high: span.low)
end

## The end `side` of a span.
def end_of(span: Span, side: End) -> Int
  case side
    End.Low -> return span.low
    End.High -> return span.high
  end
end

## The high end of the normalized span, when it is at most `limit`.
def capped(low: Int, high: Int, limit: Int) -> Optional[Int]
  top = end_of(normalize(Span(low: low, high: high)), End.High)
  return none if top > limit

  some(top)
end

## `capped`, with `limit` in place of no value.
def capped_or(low: Int, high: Int, limit: Int) -> Int
  case capped(low, high, limit)
    some(top) -> return top
    none -> return limit
  end
end

## Each value that can halt, in the order the VM runs them: the fields as written (`high` first), the new value of
## `with`, the payload of `some`, then the sums.
def build_order(a: Int, b: Int) -> Int
  span = Span(high: 10 / a, low: [1][b]).with(low: 10 / (a - 1))
  case some(10 / (b + 1))
    some(v) -> return span.low + span.high + v
    none -> return 0
  end
end

## A law: normalizing twice gives the span of normalizing once. Its proof is in
## `Agentica/Samples/Records/Proofs/NormalizeTwice.lean`.
def normalize_twice(low: Int, high: Int) -> Bool
  once = normalize(Span(low: low, high: high))
  twice = normalize(once)
  once.low == twice.low and once.high == twice.high
end
