import Proofs.BlsPairingCheck.RISCVMulBounds
import Proofs.BlsPairingCheck.RISCVTravel
import Proofs.BlsPairingCheck.RISCVRam

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsFpNeg (modulus modulusWords)

open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

open Crypto.BlsFp12MulStandard.RISCV64 in
structure MulValues (cpu : Crypto.RISCV64.CPU) (mem : Arm64.Memory) : Prop where
  arithmeticMatch : ∀ op, readLimbs mem (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : mem.read64 ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localMatch : ∀ op, readLimbs mem (localPool cpu op).base = modulusWords

open Crypto.BlsFp12MulStandard.RISCV64 in
structure MulTable (start cpu : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : BlsPairingCheck.Layout) : Prop where
  arithmetic : ∀ op, BlsFpPow.RISCV64.Standard.Window (arithmeticPool cpu op)
  localWindow : ∀ op, BlsFpPow.RISCV64.Standard.Window (localPool cpu op)
  code : ∀ p, internal l (RISCV64.stack start).full p → ¬(∃ j : BlsFp12MulStandard.RISCV64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (RISCV64.stack start).full p → ¬constants cpu p
  place : ∀ j : BlsFp12MulStandard.RISCV64.Image, ChunkCodePlacement j.bytes (j.address cpu) start.mem
  cover : ∀ p, (∃ j : BlsFp12MulStandard.RISCV64.Image, (j.region cpu).Contains p) → sc.protected p
  suffix : ∀ rotate j, (fits : j < (fetchSuffix rotate).size) →
    let p := (fetchImage rotate).address cpu + BitVec.ofNat 64 (byteLength (fetchImage rotate).bytes + j)
    ¬internal l (RISCV64.stack start).full p ∧ start.mem.read8 p = (fetchSuffix rotate)[j].toBitVec
  immutable : ∀ p, constants cpu p → sc.protected p ∧ ¬sc.exclusive p
  values : ∀ n : Arm64.Memory, (∀ p, constants cpu p → n.cells p = (memory start).cells p) →
    MulValues cpu n

open Crypto.BlsMillerLoop (Acc)
open EthLib.Cryptography.Bls (Fp12)
theorem ChildEntry.mul_call {f v : Fp12} (h : ChildEntry start sc l i k .mul s)
    (left : Acc (memory s) l.work f) (right : Acc (memory s) l.queue v)
    (table : MulTable start s sc l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (ram : RAM l (stack start)) (cover : ∀ p, borrowed l (stack start).full p → sc.protected p)
    (reads : ∀ p, BlsFp12MulStandard.RISCV64.constants s p → s.mem.canRead p 1 = true) :
    ∃ c : BlsFp12MulStandard.RISCV64.Invocation (mulBase start.pc), c.cpu = s ∧ c.ambient = sc := by
  have a : MulArgs l s := h.args
  obtain ⟨g,b⟩ := h.mul_bounds
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsFp12MulStandard.RISCV64.scope s).exclusive p) :
      ¬(BlsFp12MulStandard.RISCV64.scope s).shared p := by
    have inside := h.mul_writes p hit
    rintro (code|constant|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · rcases input with x | y
      · exact hit.elim (fun out => g.separate p ⟨x,out⟩) (fun stk => g.inputStack p ⟨x,stk⟩)
      · exact hit.elim (fun out => b.separate p ⟨y,out⟩) (fun stk => b.inputStack p ⟨y,stk⟩)
  have pc : s.pc = mulBase start.pc := h.target
  have m : BlsFp12MulStandard.RISCV64.Mapped s s := by
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,?_⟩
    · rw [mul_address pc]
      exact h.placed.image (.mul j)
    · rw [mul_address pc]
      exact h.placed.exec (.mul j)
    · rw [mul_address pc]
      exact h.placed.even (.mul j)
    · intro rotate j fit
      have z := table.suffix rotate j fit
      exact (read8_of_cell _ (kept _ z.1)).trans z.2
  have held (p : Word) (hit : (BlsFp12MulStandard.RISCV64.scope s).protected p) : sc.protected p := by
    rcases hit with (code|constant|input)|dst
    · exact table.cover p code
    · exact (table.immutable p constant).1
    · apply cover p
      apply Or.inr
      apply Or.inr
      apply Or.inl
      rw [a.areas.1,a.areas.2.1] at input
      exact input.elim (l.acc_in p) (h.access.frame.conjugate.inside p)
    · exact cover p (.inr (.inr (h.mul_writes p dst)))
  exact ⟨{
    cpu := s
    pc := pc
    mapped := m
    placement := fun j => ⟨(table.place j).window,m.exec j,(table.place j).packed⟩
    returnAligned := by rw [h.link];exact h.returned
    stackAligned := by rw [h.stack];exact h.aligned
    stackAvailable := h.space (by change 3104 ≤ 3840;decide)
    stackRAM := by rw [mul_stack,h.stack];exact ram.child (by change 3104 ≤ 3840;decide) (by decide)
    input := (h.mul_ram ram).1
    other := (h.mul_ram ram).2.1
    output := (h.mul_ram ram).2.2
    arithmetic := table.arithmetic
    arithmeticMatch := w.arithmeticMatch
    arithmeticInverse := w.arithmeticInverse
    localWindow := table.localWindow
    localMatch := w.localMatch
    inputOutput := g.separate
    otherOutput := b.separate
    inputStack := g.inputStack
    otherStack := b.inputStack
    outputStack := g.outputStack
    separated := sep
    readInput := g.readInput
    readOther := b.readInput
    readOutput := g.readOutput
    writeOutput := g.writeOutput
    readStack := g.readStack
    writeStack := g.writeStack
    readConstants := reads
    inputCanonical := a.canonical_input left
    otherCanonical := a.canonical_other right
    ambient := sc
    ambientIncludes := held
    ambientConstantReadOnly := fun p hit => (table.immutable p hit).2
    permissions := h.perm },rfl,rfl⟩

#print axioms ChildEntry.mul_call

end Crypto.BlsPairingCheck.RISCV64
