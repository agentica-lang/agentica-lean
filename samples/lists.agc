## Functions that call themselves on the tail of a list: the translator writes them to `Agentica/Samples/Lists.lean`
## as Lean's structural recursion on the list, and the differential test runs both.

## Whether `value` is an item of `items`, one item at a time.
def member(items: List[Int], value: Int) -> Bool
  return false if items.empty?
  return true if items[0] == value

  member(items.drop(1), value)
end

## The number of items, counted one at a time.
def length_of(items: List[Int]) -> Int
  if items.size == 0
    0
  else
    1 + length_of(items.drop(1))
  end
end

## A law: `member` agrees with the builtin `include?` for every list and value. Its proof is in
## `Agentica/Samples/Lists/Proofs/MemberAgrees.lean`.
def member_agrees(items: List[Int], value: Int) -> Bool
  found = member(items, value)
  return items.include?(value) if found

  !items.include?(value)
end
