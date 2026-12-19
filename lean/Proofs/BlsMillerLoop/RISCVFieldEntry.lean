import Proofs.BlsMillerLoop.RISCVFieldRAM

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_scope restricted_read64)
open EthLib.Cryptography.Bls (Fp12)

variable {b : Buffers} {k : Stack} {start s : CPU} {outer : BorrowScope}
  {m : Arm64.Memory} {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem SquareArgs.entry (a : SquareArgs b s) (v : FieldReady b k start s)
    (pc : s.pc = squareBase start.pc) (room : 2528 ≤ k.depth)
    (table : SquareTable b k (anchor start (squareBase start.pc)) m) (same : Preserves b k m (memory s))
    (place : Placement start outer) (ram : FieldRAM b k)
    (suffix : SquareSuffix s s.mem)
    (rd : ∀ p, BlsFp12Square.RISCV64.constants s p → s.mem.canRead p 1 = true)
    (acc : Acc (memory s) b.f f) :
    ∃ c : BlsFp12Square.RISCV64.Invocation (squareBase start.pc), c.cpu = squareView s := by
  have now := (table.move (t := s) pc).current same
  have g := a.slice v room
  obtain ⟨mapped,placed⟩ := now.mapping pc v.placed place suffix
  have stackRAM := ram.child room (by decide : 0 < 2528)
  rw [← v.top,← square_stack] at stackRAM
  have wi : BlsFpPow.RISCV64.Standard.Window (BlsFp12Square.RISCV64.inputArea s) := by
    rw [BlsFp12Square.RISCV64.inputArea,a.areas.1]
    exact ram.squareInput v
  have wo : BlsFpPow.RISCV64.Standard.Window (BlsFp12Square.RISCV64.outputArea s) := by
    rw [BlsFp12Square.RISCV64.outputArea,a.areas.2]
    exact ram.squareOutput v
  let scope := BlsFp12Square.RISCV64.scope s
  have address (i : BlsFp12Square.RISCV64.Image) : i.address (squareView s) = i.address s :=
    (square_address (t := squareView s) (s := start) pc i).trans (square_address pc i).symm
  have mapped' : BlsFp12Square.RISCV64.Mapped (squareView s) (squareView s) := by
    refine ⟨?_,?_,?_ ,?_⟩
    · intro i;rw [address];exact mapped.code i
    · intro i;rw [address];exact mapped.exec i
    · intro i;rw [address];exact mapped.aligned i
    · intro turn j fit;rw [address];exact mapped.suffix turn j fit
  refine ⟨{
    cpu := squareView s, pc := pc, mapped := mapped'
    placement := fun i => by rw [address];exact placed i
    returnAligned := v.link, stackAligned := v.sa, stackAvailable := v.available room
    stackRAM := stackRAM, input := wi, output := wo, arithmetic := now.window
    arithmeticMatch := fun op => (view_limbs scope s (BlsFp12Square.RISCV64.arithmeticPool s op).base).trans (now.values op)
    arithmeticInverse := (restricted_read64 scope s.mem _).trans now.inverse
    localWindow := now.localWindow
    localMatch := fun op => (view_limbs scope s (BlsFp12Square.RISCV64.localPool s op).base).trans (now.localValue op)
    inputOutput := g.inputOutput 0, inputStack := g.inputStack 0, outputStack := g.outputStack
    separated := now.separate a v room
    readInput := fun p h => view_read (s := s) (sc := scope) (g.readInput 0 p h)
      (.inl (.inr (.inr h)))
    readOutput := fun p h => view_read (s := s) (sc := scope) (g.readOutput p h) (.inr (.inl h))
    writeOutput := fun p h => view_write (s := s) (sc := scope) (g.writeOutput p h) (.inl h)
    readStack := fun p h => view_read (s := s) (sc := scope) (g.readStack p h) (.inr (.inr h))
    writeStack := fun p h => view_write (s := s) (sc := scope) (g.writeStack p h) (.inr h)
    readConstants := fun p h => view_read (s := s) (sc := scope) (rd p h) (.inl (.inr (.inl h)))
    inputCanonical := fun i => by rw [view_square];exact a.valid acc i
    permissions := restricted_scope scope s.mem },rfl⟩

theorem MultiplyArgs.entry (a : MultiplyArgs b s) (v : FieldReady b k start s)
    (pc : s.pc = lineBase start.pc) (room : 1840 ≤ k.depth)
    (table : LineTable b k (anchor start (lineBase start.pc)) m) (same : Preserves b k m (memory s))
    (place : Placement start outer) (ram : FieldRAM b k)
    (rd : ∀ p, BlsFp12MulLineStandard.RISCV64.constants s p → s.mem.canRead p 1 = true)
    (pending : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.RISCV64.Invocation (lineBase start.pc), c.cpu = lineView s := by
  have now := (table.move (t := s) pc).current same
  have g := a.slice v room
  obtain ⟨mapped,placed⟩ := now.mapping pc v.placed place
  have stackRAM := ram.child room (by decide : 0 < 1840)
  rw [← v.top,← mullinestandard_stack] at stackRAM
  have wi (j : Fin 3) : BlsFpPow.RISCV64.Standard.Window (BlsFp12MulLineStandard.RISCV64.inputArea s j) := by
    rw [a.areas.1]
    exact ram.inputs v j
  have wo : BlsFpPow.RISCV64.Standard.Window (BlsFp12MulLineStandard.RISCV64.outputArea s) := by
    rw [a.areas.2]
    exact ram.product v
  let scope := BlsFp12MulLineStandard.RISCV64.scope s
  have address (i : BlsFp12MulLineStandard.RISCV64.Image) : i.address (lineView s) = i.address s :=
    (line_address (t := lineView s) (s := start) pc i).trans (line_address pc i).symm
  have mapped' : BlsFp12MulLineStandard.RISCV64.Mapped (lineView s) (lineView s) := by
    refine ⟨?_,?_,?_ ⟩
    · intro i;rw [address];exact mapped.code i
    · intro i;rw [address];exact mapped.exec i
    · intro i;rw [address];exact mapped.aligned i
  refine ⟨{
    cpu := lineView s, pc := pc, mapped := mapped'
    placement := fun i => by rw [address];exact placed i
    returnAligned := v.link, stackAligned := v.sa, stackAvailable := v.available room
    stackRAM := stackRAM, input := wi, output := wo, arithmetic := now.window
    arithmeticMatch := fun op => (view_limbs scope s (BlsFp12MulLineStandard.RISCV64.arithmeticPool s op).base).trans (now.values op)
    arithmeticInverse := (restricted_read64 scope s.mem _).trans now.inverse
    inputOutput := g.inputOutput, inputStack := g.inputStack, outputStack := g.outputStack
    separated := now.separate a v room
    readInput := fun j p h => view_read (s := s) (sc := scope) (g.readInput j p h)
      (.inl (.inr (.inr ⟨j,h⟩)))
    readOutput := fun p h => view_read (s := s) (sc := scope) (g.readOutput p h) (.inr (.inl h))
    writeOutput := fun p h => view_write (s := s) (sc := scope) (g.writeOutput p h) (.inl h)
    readStack := fun p h => view_read (s := s) (sc := scope) (g.readStack p h) (.inr (.inr h))
    writeStack := fun p h => view_write (s := s) (sc := scope) (g.writeStack p h) (.inr h)
    readConstants := fun p h => view_read (s := s) (sc := scope) (rd p h) (.inl (.inr (.inl h)))
    inputReduced := fun i => by rw [view_line];exact a.reduced pending i
    ambient := scope, ambientIncludes := fun _ h => h
    ambientConstantReadOnly := fun p h w => now.separate a v room p w (.inr (.inl h))
    permissions := restricted_scope scope s.mem },rfl⟩

#print axioms SquareArgs.entry
#print axioms MultiplyArgs.entry

end Crypto.BlsMillerLoop.RISCV64
