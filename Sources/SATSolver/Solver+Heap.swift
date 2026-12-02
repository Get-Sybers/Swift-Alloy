extension Solver {
  mutating func bumpVariable(_ v: Int32) {
    activity[Int(v)] += variableIncrement
    if activity[Int(v)] > 1e100 {
      for i in activity.indices { activity[i] *= 1e-100 }
      variableIncrement *= 1e-100
    }
    if heapIndex[Int(v)] >= 0 { siftUp(Int(heapIndex[Int(v)])) }
  }

  mutating func heapInsert(_ v: Int32) {
    heapIndex[Int(v)] = Int32(heap.count)
    heap.append(v)
    siftUp(heap.count - 1)
  }

  mutating func heapRemoveMax() -> Int32? {
    guard let last = heap.popLast() else { return nil }
    guard !heap.isEmpty else {
      heapIndex[Int(last)] = -1
      return last
    }
    let top = heap[0]
    heapIndex[Int(top)] = -1
    heap[0] = last
    heapIndex[Int(last)] = 0
    siftDown(0)
    return top
  }

  mutating func siftUp(_ start: Int) {
    var i = start
    let v = heap[i]
    let a = activity[Int(v)]
    while i > 0 {
      let parent = (i - 1) >> 1
      let pv = heap[parent]
      guard activity[Int(pv)] < a else { break }
      heap[i] = pv
      heapIndex[Int(pv)] = Int32(i)
      i = parent
    }
    heap[i] = v
    heapIndex[Int(v)] = Int32(i)
  }

  mutating func siftDown(_ start: Int) {
    var i = start
    let v = heap[i]
    let a = activity[Int(v)]
    let n = heap.count
    while true {
      var child = 2 * i + 1
      guard child < n else { break }
      if child + 1 < n && activity[Int(heap[child + 1])] > activity[Int(heap[child])] { child += 1 }
      let cv = heap[child]
      guard activity[Int(cv)] > a else { break }
      heap[i] = cv
      heapIndex[Int(cv)] = Int32(i)
      i = child
    }
    heap[i] = v
    heapIndex[Int(v)] = Int32(i)
  }
}
