import Proofs.BlsMillerLoop.X86FieldReady
import Proofs.BlsFp12CyclotomicPow.X86ChildContext

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFp12CyclotomicPow.X86_64 (read_restricted write_restricted code_restricted)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView byteView_read64)
open EthLib.Cryptography.Bls (Fp12)

variable [FeatureProfile] {b : Buffers} {k : Stack} {start s : Cpu} {auth : Authority}
  {m : Arm64.Memory} {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

omit [FeatureProfile] in
theorem limbs (m : Mem) (p : Word) : readLimbs m p = readWords (byteView m) p := by
  exact BlsFp2Inverse.X86_64.limbs_view m p

local instance : BlsFp12CyclotomicPow.X86_64.FeatureProfile := ⟨BlsG2Double.X86_64.hasADX⟩

theorem SquareArgs.entry (a : SquareArgs b s) (v : FieldReady b k start s auth)
    (pc : s.rip = squareBase start.rip) (room : 2344 ≤ k.depth)
    (table : SquareTable b k (anchor start (squareBase start.rip)) m) (same : Preserves b k m (memory s))
    (rd : ∀ p, BlsFp12Square.X86_64.constants s p → X86.canonical p = true ∧ auth.readable p)
    (acc : Acc (memory s) b.f f) :
    ∃ c : BlsFp12Square.X86_64.Invocation (squareBase start.rip),
      c.cpu = s ∧ c.authority = restrict auth (BlsFp12Square.X86_64.scope s) := by
  have now := (table.move (t := s) pc).current same
  have g := a.slice v room
  have incoming : BlsFp12Square.X86_64.incoming s = k.returnSlot := link_eq v.top v.link
  have sep := (v.placed.execute .wrapper).separate
  have ai : (s.regs.get .rdi).toNat % 8 = 0 := by rw [a.input];exact v.aligned.acc
  have ao : (s.regs.get .rsi).toNat % 8 = 0 := by rw [a.result];exact v.aligned.work
  refine ⟨{
    cpu := s, authority := restrict auth (BlsFp12Square.X86_64.scope s), pc := pc, live := v.live
    codeLoaded := ?_, codeRights := ?_, codeValid := fun j => (now.code j).valid
    permissions := restricted _ _, wx := fun p ex wr => sep p ex.1 wr.1
    stackAvailable := v.available room, stackAligned := v.sa
    inputAligned := ai, outputAligned := ao, inputValid := g.inputValid 0, outputValid := g.outputValid
    incomingValid := by rw [incoming];exact g.linkValid
    arithmeticValid := fun op => (now.pools op).valid
    arithmeticMatch := fun op => by rw [limbs];exact now.values op
    arithmeticInverse := by rw [byteView_read64];exact now.inverse
    localExtent := fun op => (now.auxiliary op).valid, localAligned := now.localAligned
    localMatch := fun op => by rw [limbs];exact now.localValue op
    inputOutput := g.inputOutput 0, inputStack := g.inputStack 0, outputStack := g.outputStack
    separated := now.separate a v room, canonicalTarget := table.target, canonicalLink := table.link
    returnCanonical := v.target
    readInput := read_restricted (g.readInput 0)
      (fun _ h => .inl (.inr (.inr (.inr h))))
    readStack := read_restricted g.readStack (fun _ h => .inr (.inr h))
    writeStack := write_restricted g.writeStack (fun _ h => .inr h)
    readOutput := read_restricted g.readOutput (fun _ h => .inr (.inl h))
    writeOutput := write_restricted g.writeOutput (fun _ h => .inl h)
    readIncoming := read_restricted (by rw [incoming];exact g.readLink) (fun _ h => .inl (.inr (.inr (.inl h))))
    readConstants := fun p h => ⟨(rd p h).1,(rd p h).2,.inl (.inr (.inl h))⟩
    canonicalInput := a.valid acc },rfl,rfl⟩
  · intro j
    rw [square_address pc]
    exact v.placed.image (.square j)
  · intro j
    apply code_restricted (a := auth)
    · rw [square_address pc]
      exact v.placed.execute (.square j)
    · exact (now.code j).valid
    · exact fun _ h => .inl (.inl ⟨j,h⟩)

theorem MultiplyArgs.entry (a : MultiplyArgs b s) (v : FieldReady b k start s auth)
    (pc : s.rip = lineBase start.rip) (room : 1704 ≤ k.depth)
    (table : LineTable b k (anchor start (lineBase start.rip)) m) (same : Preserves b k m (memory s))
    (rd : ∀ p, BlsFp12MulLineStandard.X86_64.constants s p → X86.canonical p = true ∧ auth.readable p)
    (pending : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.X86_64.Invocation (lineBase start.rip),
      c.cpu = s ∧ c.authority = restrict auth (BlsFp12MulLineStandard.X86_64.scope s) := by
  have now := (table.move (t := s) pc).current same
  have g := a.slice v room
  have incoming : BlsFp12MulLineStandard.X86_64.incoming s = k.returnSlot := link_eq v.top v.link
  have sep := (v.placed.execute .wrapper).separate
  have ai (j : Fin 3) : ((BlsFp12MulLineStandard.X86_64.layout s).inputBase j).toNat % 8 = 0 := by
    change (BlsFp12MulLineStandard.X86_64.inputArea s j).base.toNat % 8 = 0
    rw [a.areas.1]
    exact v.aligned.mulIn j
  have ao : (s.regs.get .rdx).toNat % 8 = 0 := by rw [a.result];exact v.aligned.temp
  refine ⟨{
    cpu := s, authority := restrict auth (BlsFp12MulLineStandard.X86_64.scope s), pc := pc, live := v.live
    codeLoaded := ?_, codeRights := ?_, codeValid := fun j => (now.code j).valid
    permissions := restricted _ _, wx := fun p ex wr => sep p ex.1 wr.1
    stackAvailable := v.available room, stackAligned := v.sa
    inputAligned := ai, outputAligned := ao, inputValid := g.inputValid, outputValid := g.outputValid
    incomingValid := by rw [incoming];exact g.linkValid
    arithmeticValid := fun op => (now.pools op).valid
    arithmeticMatch := fun op => by rw [limbs];exact now.values op
    arithmeticInverse := by rw [byteView_read64];exact now.inverse
    inputOutput := g.inputOutput, inputStack := g.inputStack, outputStack := g.outputStack
    separated := now.separate a v room, canonicalTarget := table.target, canonicalLink := table.link
    returnCanonical := v.target
    readInput := fun j => read_restricted (g.readInput j)
      (fun _ h => .inl (.inr (.inr (.inr ⟨j,h⟩))))
    readStack := read_restricted g.readStack (fun _ h => .inr (.inr h))
    writeStack := write_restricted g.writeStack (fun _ h => .inr h)
    readOutput := read_restricted g.readOutput (fun _ h => .inr (.inl h))
    writeOutput := write_restricted g.writeOutput (fun _ h => .inl h)
    readIncoming := read_restricted (by rw [incoming];exact g.readLink) (fun _ h => .inl (.inr (.inr (.inl h))))
    readConstants := fun p h => ⟨(rd p h).1,(rd p h).2,.inl (.inr (.inl h))⟩
    reduced := a.reduced pending },rfl,rfl⟩
  · intro j
    rw [line_address pc]
    exact v.placed.image (.line j)
  · intro j
    apply code_restricted (a := auth)
    · rw [line_address pc]
      exact v.placed.execute (.line j)
    · exact (now.code j).valid
    · exact fun _ h => .inl (.inl ⟨j,h⟩)

#print axioms limbs
#print axioms SquareArgs.entry
#print axioms MultiplyArgs.entry

end Crypto.BlsMillerLoop.X86_64
