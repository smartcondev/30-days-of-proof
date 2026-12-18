import LeanPlayground

def main : IO Unit := do
  IO.println "30 Days of Proof: every function below is formally verified"
  IO.println s!"maxOfList [3, -7, 9, 4]            = {repr (maxOfList [3, -7, 9, 4])}"
  IO.println s!"sumOfListFoldl [3, -7, 9, 4]       = {sumOfListFoldl [3, -7, 9, 4]}"
  IO.println s!"listContains [3, -7, 9, 4] 9       = {listContains [3, -7, 9, 4] 9}"
  IO.println s!"linearSearch [5, 3, 9, 3] 3        = {repr (linearSearch [5, 3, 9, 3] 3)}"
  IO.println s!"euclidGcd 1071 462                 = {euclidGcd 1071 462}"
  IO.println s!"fastPow 3 5                        = {fastPow 3 5}"
  IO.println s!"isqrt 1000                         = {isqrt 1000}"
  IO.println s!"insertionSort [7, 4, 3, 8, 1]      = {insertionSort [7, 4, 3, 8, 1]}"
  IO.println s!"binarySearch #[1, 3, 4, 7, 8] 7    = {repr (binarySearch #[1, 3, 4, 7, 8] 7)}"
  IO.println s!"mergeSort [5, 2, 9, 1, 5, 6, -3]   = {mergeSort [5, 2, 9, 1, 5, 6, -3]}"
  IO.println s!"quickSort [5, 2, 9, 1, 5, 6, -3]   = {quickSort [5, 2, 9, 1, 5, 6, -3]}"
  IO.println s!"kadane [-2, 1, -3, 4, -1, 2, 1, -5, 4] = {kadane [-2, 1, -3, 4, -1, 2, 1, -5, 4]}"
  IO.println s!"heapSort #[5, 2, 9, 1, 5, 6, -3]   = {heapSort #[5, 2, 9, 1, 5, 6, -3]}"
