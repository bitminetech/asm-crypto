import Proofs.BlsG1InSubgroup.RISCVScalarRetirement

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.RISCV64.SailPort
open Crypto.BlsG1Mul.Standard.RISCV64
  (Image imagesAt scopeAt SailRun EntryResources AmbientResult transport_result traceCount
    ambient_entry_return_pair images_public replay_platform entryStack)
open Crypto.BlsG1Double (coordinates pointValue onCurve pointRegion)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

structure ScalarBorrow (scope : BorrowScope) (entry actual : CPU) : Prop where
  agreement : BorrowAgreement scope.protected entry actual
  held : ∀ p, (scopeAt entry).protected p → scope.protected p
  exclusive : ∀ p, (scopeAt entry).exclusive p → scope.exclusive p
  code : Loaded (imagesAt entry) actual.mem
  placed : ∀ r : Image, ChunkCodePlacement ((imagesAt entry).bytes r) ((imagesAt entry).address r) actual.mem
  ram : ∀ p, scope.protected p → RAMWindow p 1

structure ScalarPublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  result : a.reg 12#5 = b.reg 12#5
  scalar : a.reg 11#5 = b.reg 11#5
  point : a.reg 10#5 = b.reg 10#5

theorem scalar_sail_pair {scopeA scopeB : BorrowScope} {envA : MemorySchedule scopeA.protected}
    {envB : MemorySchedule scopeB.protected} {tick : Nat} {a b actualA actualB : CPU} {p q : G1 Fp}
    (entryA : EntryResources a) (entryB : EntryResources b)
    (pointA : pointValue a.mem (a.reg 10#5) = coordinates p)
    (pointB : pointValue b.mem (b.reg 10#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q) (samePublic : ScalarPublic a b)
    (borrowA : ScalarBorrow scopeA a actualA) (borrowB : ScalarBorrow scopeB b actualB)
    {mA mB : Machine} (boardA : ScalarBoard mA) (boardB : ScalarBoard mB)
    (viewA : StateAgrees mA actualA) (viewB : StateAgrees mB actualB) :
    ∃ outA outB finalA finalB events,
      SailRun envA tick mA actualA events finalA outA ∧
      SailRun envB tick mB actualB events finalB outB ∧
      StateAgrees finalA outA ∧ StateAgrees finalB outB ∧
      SystemRegistersAgree mA finalA ∧ SystemRegistersAgree mB finalB ∧
      AmbientResult a outA p ∧ AmbientResult b outB q ∧ events.length = traceCount ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess scopeA (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess scopeB (memoryEvent access)) ∧
      (∀ addr, scopeA.protected addr → ¬(entryStack a).Contains addr →
        ¬(pointRegion (a.reg 12#5)).Contains addr → outA.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, scopeB.protected addr → ¬(entryStack b).Contains addr →
        ¬(pointRegion (b.reg 12#5)).Contains addr → outB.mem.cells addr = b.mem.cells addr) := by
  obtain ⟨x,y,events,pathA,pathB,rightsA,rightsB,retA,retB,statusA,statusB,
    valueA,valueB,mathA,mathB,frameA,frameB,count⟩ :=
    ambient_entry_return_pair a b entryA entryB pointA pointB curveA curveB
      samePublic.pc samePublic.stack samePublic.result samePublic.scalar samePublic.point
  have pathBAt : Replay (imagesAt b) b events y := by
    simpa only [images_public a b samePublic.pc] using pathB
  obtain ⟨mX,outA,runA,agreeA,systemA,sameA,accessA⟩ := retire_scalar
    (env := envA) (tick := tick) pathA rightsA borrowA.held borrowA.exclusive borrowA.agreement
    borrowA.code borrowA.placed borrowA.ram boardA viewA
  obtain ⟨mY,outB,runB,agreeB,systemB,sameB,accessB⟩ := retire_scalar
    (env := envB) (tick := tick) pathBAt rightsB borrowB.held borrowB.exclusive borrowB.agreement
    borrowB.code borrowB.placed borrowB.ram boardB viewB
  have agreesA : BorrowAgreement (scopeAt a).protected x outA :=
    ⟨sameA.pc, sameA.registers, fun p h => sameA.memory p (borrowA.held p h)⟩
  have agreesB : BorrowAgreement (scopeAt b).protected y outB :=
    ⟨sameB.pc, sameB.registers, fun p h => sameB.memory p (borrowB.held p h)⟩
  have resultA := transport_result a x outA p entryA agreesA retA statusA
    ⟨replay_platform a a x pathA entryA.loaded 3#5 (.inl rfl),
      replay_platform a a x pathA entryA.loaded 4#5 (.inr rfl)⟩ valueA mathA frameA
  have resultB := transport_result b y outB q entryB agreesB retB statusB
    ⟨replay_platform b b y pathBAt entryB.loaded 3#5 (.inl rfl),
      replay_platform b b y pathBAt entryB.loaded 4#5 (.inr rfl)⟩ valueB mathB frameB
  exact ⟨outA,outB,mX,mY,events,runA,runB,agreeA,agreeB,systemA,systemB,resultA,resultB,count,accessA,accessB,
    fun addr held awayStack awayResult =>
      (sameA.memory addr held).symm.trans (frameA addr awayStack awayResult),
    fun addr held awayStack awayResult =>
      (sameB.memory addr held).symm.trans (frameB addr awayStack awayResult)⟩

#print axioms scalar_sail_pair

end Crypto.BlsG1InSubgroup.RISCV64
