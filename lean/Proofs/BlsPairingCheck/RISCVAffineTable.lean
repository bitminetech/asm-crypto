import Proofs.BlsPairingCheck.RISCVReady
import Proofs.BlsPairingCheck.RISCVReduced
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

open Crypto.BlsG1Affine.RISCV64 in
structure G1Values (cpu : Crypto.RISCV64.CPU) (mem : Arm64.Memory) : Prop where
  exponentMatch : (readLimbs mem (Crypto.BlsFpInverse.RISCV64.Standard.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs mem (Crypto.BlsFpInverse.RISCV64.Standard.oneArea (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs mem (Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase cpu)).base = modulusWords
  inverseMatch : mem.read64 ((Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

open Crypto.BlsG1Affine.RISCV64 in
structure G1Table (start cpu : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : BlsPairingCheck.Layout) : Prop where
  exponent : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFpInverse.RISCV64.Standard.exponentArea (inverseBase cpu))
  pool : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase cpu))
  one : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFpInverse.RISCV64.Standard.oneArea (inverseBase cpu))
  code : ∀ p, internal l (RISCV64.stack start).full p → ¬(∃ j : BlsG1Affine.RISCV64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (RISCV64.stack start).full p → ¬constants cpu p
  place : ∀ j : BlsG1Affine.RISCV64.Image, ChunkCodePlacement j.bytes (j.address cpu) start.mem
  cover : ∀ p, (∃ j : BlsG1Affine.RISCV64.Image, (j.region cpu).Contains p) → sc.protected p
  immutable : ∀ p, constants cpu p → sc.protected p ∧ ¬sc.exclusive p
  values : ∀ n : Arm64.Memory, (∀ p, constants cpu p → n.cells p = (memory start).cells p) →
    G1Values cpu n
theorem ChildEntry.g1_call (h : ChildEntry start sc l i k .g1 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G1Table start s sc l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (ram : RAM l (stack start)) (cover : ∀ p, borrowed l (stack start).full p → sc.protected p)
    (reads : ∀ p, BlsG1Affine.RISCV64.constants s p → s.mem.canRead p 1 = true) :
    ∃ c : BlsG1Affine.RISCV64.Invocation (g1Base start.pc), c.cpu = s ∧ c.ambient = sc := by
  have a : G1Args l i k s := h.args
  have g := h.g1_bounds hi hk
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsG1Affine.RISCV64.scope s).exclusive p) :
      ¬(BlsG1Affine.RISCV64.scope s).shared p := by
    have inside := h.g1_writes hk p hit
    rintro (code|constant|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · exact hit.elim (fun out => g.separate p ⟨input,out⟩) (fun stk => g.inputStack p ⟨input,stk⟩)
  have pc : s.pc = g1Base start.pc := h.target
  have m : BlsG1Affine.RISCV64.Mapped s s := by
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
    · rw [g1_address pc]
      exact h.placed.image (.g1 j)
    · rw [g1_address pc]
      exact h.placed.exec (.g1 j)
    · rw [g1_address pc]
      exact h.placed.even (.g1 j)
  have held (p : Word) (hit : (BlsG1Affine.RISCV64.scope s).protected p) : sc.protected p := by
    rcases hit with (code|constant|input)|dst
    · exact table.cover p code
    · exact (table.immutable p constant).1
    · rw [a.source] at input
      exact cover p (.inl ((h.access.frame.g1Source hi).inside p input))
    · exact cover p (.inr (.inr (h.g1_writes hk p dst)))
  exact ⟨{
    cpu := s
    pc := pc
    mapped := m
    placement := fun j => ⟨(table.place j).window,m.exec j,(table.place j).packed⟩
    returnAligned := by rw [h.link];exact h.returned
    stackAligned := by rw [h.stack];exact h.aligned
    stackAvailable := h.space (by change 1376 ≤ 3840;decide)
    stackRAM := by rw [g1_stack,h.stack];exact ram.child (by change 1376 ≤ 3840;decide) (by decide)
    input := ⟨g.input,g.inputAligned,by rw [a.source];exact ram.g1Source hi⟩
    output := ⟨g.output,g.outputAligned,by rw [a.dest];exact ram.g1Dest hk⟩
    exponent := table.exponent
    pool := table.pool
    one := table.one
    inputOutput := g.separate
    inputStack := g.inputStack
    outputStack := g.outputStack
    separated := sep
    readInput := g.readInput
    writeOutput := g.writeOutput
    readStack := g.readStack
    writeStack := g.writeStack
    readConstants := reads
    exponentMatch := w.exponentMatch
    oneMatch := w.oneMatch
    poolMatch := w.poolMatch
    inverseMatch := w.inverseMatch
    inputReduced := a.reduced valid
    ambient := sc
    ambientIncludes := held
    ambientConstantReadOnly := fun p hit => (table.immutable p hit).2
    permissions := h.perm },rfl,rfl⟩

open Crypto.BlsG2Affine.RISCV64 in
structure G2Values (cpu : Crypto.RISCV64.CPU) (mem : Arm64.Memory) : Prop where
  inverseAddMatch : readLimbs mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu)).base = modulusWords
  multiplyModulus : ∀ op, readLimbs mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : mem.read64 ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareModulus : ∀ op, readLimbs mem (squarePool cpu op).base = modulusWords
  squareInverse : mem.read64 ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base = modulusWords
  inverseMatch : mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

open Crypto.BlsG2Affine.RISCV64 in
structure G2Table (start cpu : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : BlsPairingCheck.Layout) : Prop where
  exponent : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu))
  pool : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu))
  inverseAdd : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu))
  inverseNegate : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu))
  one : BlsFpPow.RISCV64.Standard.Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu))
  multiplyPoolWindow : ∀ op, BlsFpPow.RISCV64.Standard.Window (multiplyPool cpu op)
  squarePoolWindow : ∀ op, BlsFpPow.RISCV64.Standard.Window (squarePool cpu op)
  code : ∀ p, internal l (RISCV64.stack start).full p → ¬(∃ j : BlsG2Affine.RISCV64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (RISCV64.stack start).full p → ¬constants cpu p
  place : ∀ j : BlsG2Affine.RISCV64.Image, ChunkCodePlacement j.bytes (j.address cpu) start.mem
  cover : ∀ p, (∃ j : BlsG2Affine.RISCV64.Image, (j.region cpu).Contains p) → sc.protected p
  immutable : ∀ p, constants cpu p → sc.protected p ∧ ¬sc.exclusive p
  values : ∀ n : Arm64.Memory, (∀ p, constants cpu p → n.cells p = (memory start).cells p) →
    G2Values cpu n
theorem ChildEntry.g2_call (h : ChildEntry start sc l i k .g2 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G2Table start s sc l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (ram : RAM l (stack start)) (cover : ∀ p, borrowed l (stack start).full p → sc.protected p)
    (reads : ∀ p, BlsG2Affine.RISCV64.constants s p → s.mem.canRead p 1 = true) :
    ∃ c : BlsG2Affine.RISCV64.Invocation (g2Base start.pc), c.cpu = s ∧ c.ambient = sc := by
  have a : G2Args l i k s := h.args.1
  have g := h.g2_bounds hi hk
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsG2Affine.RISCV64.scope s).exclusive p) :
      ¬(BlsG2Affine.RISCV64.scope s).shared p := by
    have inside := h.g2_writes hk p hit
    rintro (code|constant|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · exact hit.elim (fun out => g.separate p ⟨input,out⟩) (fun stk => g.inputStack p ⟨input,stk⟩)
  have pc : s.pc = g2Base start.pc := h.target
  have m : BlsG2Affine.RISCV64.Mapped s s := by
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
    · rw [g2_address pc]
      exact h.placed.image (.g2 j)
    · rw [g2_address pc]
      exact h.placed.exec (.g2 j)
    · rw [g2_address pc]
      exact h.placed.even (.g2 j)
  have held (p : Word) (hit : (BlsG2Affine.RISCV64.scope s).protected p) : sc.protected p := by
    rcases hit with (code|constant|input)|dst
    · exact table.cover p code
    · exact (table.immutable p constant).1
    · rw [a.source] at input
      exact cover p (.inl ((h.access.frame.g2Source hi).inside p input))
    · exact cover p (.inr (.inr (h.g2_writes hk p dst)))
  exact ⟨{
    cpu := s
    pc := pc
    mapped := m
    placement := fun j => ⟨(table.place j).window,m.exec j,(table.place j).packed⟩
    returnAligned := by rw [h.link];exact h.returned
    stackAligned := by rw [h.stack];exact h.aligned
    stackAvailable := h.space (by change 1648 ≤ 3840;decide)
    stackRAM := by rw [g2_stack,h.stack];exact ram.child (by change 1648 ≤ 3840;decide) (by decide)
    input := ⟨g.input,g.inputAligned,by rw [a.source];exact ram.g2Source hi⟩
    output := ⟨g.output,g.outputAligned,by rw [a.dest];exact ram.g2Dest hk⟩
    exponent := table.exponent
    pool := table.pool
    inverseAdd := table.inverseAdd
    inverseNegate := table.inverseNegate
    inverseAddMatch := w.inverseAddMatch
    inverseNegateMatch := w.inverseNegateMatch
    one := table.one
    inputOutput := g.separate
    inputStack := g.inputStack
    outputStack := g.outputStack
    separated := sep
    readInput := g.readInput
    writeOutput := g.writeOutput
    readStack := g.readStack
    writeStack := g.writeStack
    readConstants := reads
    multiplyPoolWindow := table.multiplyPoolWindow
    multiplyModulus := w.multiplyModulus
    multiplyInverse := w.multiplyInverse
    squarePoolWindow := table.squarePoolWindow
    squareModulus := w.squareModulus
    squareInverse := w.squareInverse
    exponentMatch := w.exponentMatch
    oneMatch := w.oneMatch
    poolMatch := w.poolMatch
    inverseMatch := w.inverseMatch
    inputReduced := a.reduced valid
    ambient := sc
    ambientIncludes := held
    ambientConstantReadOnly := fun p hit => (table.immutable p hit).2
    permissions := h.perm },rfl,rfl⟩

#print axioms ChildEntry.g1_call
#print axioms ChildEntry.g2_call

end Crypto.BlsPairingCheck.RISCV64
