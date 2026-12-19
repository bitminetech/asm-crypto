import Proofs.BlsPairingCheck.X86Ready
import Proofs.BlsPairingCheck.X86Reduced

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [BlsG2Double.X86_64.FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsFpNeg (modulus modulusWords)

open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFp12CyclotomicPow.X86_64 (read_restricted write_restricted code_restricted)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsMillerLoop (flip)

open Crypto.BlsG1Affine.X86_64 in
structure G1Values (cpu : X86.Cpu) (mem : X86.Mem) : Prop where
  exponentMatch : (readLimbs mem (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs mem (Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs mem (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base = modulusWords
  inverseMatch : mem.readSize .q ((Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

open Crypto.BlsG1Affine.X86_64 in
structure G1Table (start cpu : X86.Cpu) (auth : Authority) (l : BlsPairingCheck.Layout) : Prop where
  codeValid : ∀ i : BlsG1Affine.X86_64.Image, (i.region cpu).Valid
  poolValid : (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated (inverseBase cpu)).Valid
  poolAligned : (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).base.toNat % 8 = 0
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 (g1Base start.rip)) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 (g1Base start.rip)) = true
  code : ∀ p, internal l (X86_64.stack start).full p → ¬(∃ j : BlsG1Affine.X86_64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (X86_64.stack start).full p → ¬constants cpu p
  constantRead : ∀ p, constants cpu p → canonical p = true ∧ auth.readable p
  values : ∀ n : X86.Mem, (∀ p, constants cpu p → (byteView n).cells p = (memory start).cells p) →
    G1Values cpu n
theorem ChildEntry.g1_call (h : ChildEntry start auth l i k .g1 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G1Table start s auth l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (wx : ∀ p, auth.executable p → ¬auth.writable p) :
    ∃ c : BlsG1Affine.X86_64.Invocation (g1Base start.rip), c.cpu = s ∧ c.authority = restrict auth (BlsG1Affine.X86_64.scope s) := by
  have incoming : BlsG1Affine.X86_64.incoming s = (stack start).returnSlot := by
    rw [BlsG1Affine.X86_64.incoming,h.stack]
    rfl
  have a : G1Args l i k s := h.args
  have g := h.g1_bounds hi hk
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsG1Affine.X86_64.scope s).exclusive p) :
      ¬(BlsG1Affine.X86_64.scope s).shared p := by
    have inside := h.g1_writes hk p hit
    rintro (code|constant|link|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · rw [incoming] at link
      rcases hit with out | stackHit
      · rw [a.dest] at out
        exact h.access.frame.scratchStack p ⟨Stack.link_in h.fits p link,
          (h.access.frame.g1Dest hk).inside p out⟩
      · rw [g1_stack,h.stack] at stackHit
        exact Stack.child_link h.fits (by change 1208 ≤ 3624;decide) p ⟨stackHit,link⟩
    · exact hit.elim (fun out => g.separate p ⟨input,out⟩) (fun stk => g.inputStack p ⟨input,stk⟩)
  refine ⟨{
    cpu := s
    authority := restrict auth (BlsG1Affine.X86_64.scope s)
    pc := h.target
    live := h.live
    codeLoaded := ?_
    codeRights := ?_
    codeValid := table.codeValid
    permissions := restricted _ _
    wx := fun p e t => wx p e.1 t.1
    stackAvailable := h.space (by change 1208 ≤ 3624;decide)
    stackAligned := by rw [h.stack];exact h.aligned
    inputAligned := g.inputAligned
    outputAligned := g.outputAligned
    inputValid := g.input
    outputValid := g.output
    incomingValid := by rw [incoming];exact Stack.link_valid h.fits
    poolValid := table.poolValid
    exponentValid := table.exponentValid
    oneValid := table.oneValid
    poolAligned := table.poolAligned
    exponentAligned := table.exponentAligned
    inputOutput := g.separate
    inputStack := g.inputStack
    outputStack := g.outputStack
    separated := sep
    canonicalTarget := table.canonicalTarget
    canonicalLink := table.canonicalLink
    returnCanonical := by change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true;rw [h.link];exact h.returned
    readInput := read_restricted g.readInput (fun _ r => .inl (.inr (.inr (.inr r))))
    readStack := read_restricted g.readStack (fun _ r => .inr (.inr r))
    writeStack := write_restricted g.writeStack (fun _ r => .inr r)
    writeOutput := write_restricted g.writeOutput (fun _ r => .inl r)
    readIncoming := read_restricted (by rw [incoming];exact (h.access.stack (Stack.link_in h.fits)).1)
      (fun _ r => .inl (.inr (.inr (.inl r))))
    readConstants := fun p hit => ⟨(table.constantRead p hit).1,(table.constantRead p hit).2,.inl (.inr (.inl hit))⟩
    exponentMatch := w.exponentMatch
    oneMatch := w.oneMatch
    poolMatch := w.poolMatch
    inverseMatch := w.inverseMatch
    reduced := a.reduced valid },rfl,rfl⟩
  · intro j
    rw [g1_address (show s.rip = g1Base start.rip from h.target)]
    exact h.placed.image (.g1 j)
  · intro j
    apply code_restricted (a := auth)
    · rw [g1_address (show s.rip = g1Base start.rip from h.target)]
      exact h.placed.execute (.g1 j)
    · exact table.codeValid j
    · exact fun _ hit => .inl (.inl ⟨j,hit⟩)

open Crypto.BlsG2Affine.X86_64 in
structure G2Values (cpu : X86.Cpu) (mem : X86.Mem) : Prop where
  inverseAddMatch : readLimbs mem (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs mem (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).base = modulusWords
  multiplyModulus : ∀ op, readLimbs mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : mem.readSize .q ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareModulus : ∀ op, readLimbs mem (squarePool cpu op).base = modulusWords
  squareInverse : mem.readSize .q ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs mem (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs mem (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs mem (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base = modulusWords
  inverseMatch : mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

open Crypto.BlsG2Affine.X86_64 in
structure G2Table (start cpu : X86.Cpu) (auth : Authority) (l : BlsPairingCheck.Layout) : Prop where
  codeValid : ∀ i : BlsG2Affine.X86_64.Image, (i.region cpu).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base.toNat % 8 = 0
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 (g2Base start.rip)) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 (g2Base start.rip)) = true
  multiplyPoolValid : ∀ op, (multiplyPool cpu op).Valid
  squarePoolValid : ∀ op, (squarePool cpu op).Valid
  code : ∀ p, internal l (X86_64.stack start).full p → ¬(∃ j : BlsG2Affine.X86_64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (X86_64.stack start).full p → ¬constants cpu p
  constantRead : ∀ p, constants cpu p → canonical p = true ∧ auth.readable p
  values : ∀ n : X86.Mem, (∀ p, constants cpu p → (byteView n).cells p = (memory start).cells p) →
    G2Values cpu n
theorem ChildEntry.g2_call (h : ChildEntry start auth l i k .g2 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G2Table start s auth l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (wx : ∀ p, auth.executable p → ¬auth.writable p) :
    ∃ c : BlsG2Affine.X86_64.Invocation (g2Base start.rip), c.cpu = s ∧ c.authority = restrict auth (BlsG2Affine.X86_64.scope s) := by
  have incoming : BlsG2Affine.X86_64.incoming s = (stack start).returnSlot := by
    rw [BlsG2Affine.X86_64.incoming,h.stack]
    rfl
  have a : G2Args l i k s := h.args.1
  have g := h.g2_bounds hi hk
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsG2Affine.X86_64.scope s).exclusive p) :
      ¬(BlsG2Affine.X86_64.scope s).shared p := by
    have inside := h.g2_writes hk p hit
    rintro (code|constant|link|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · rw [incoming] at link
      rcases hit with out | stackHit
      · rw [a.dest] at out
        exact h.access.frame.scratchStack p ⟨Stack.link_in h.fits p link,
          (h.access.frame.g2Dest hk).inside p out⟩
      · rw [g2_stack,h.stack] at stackHit
        exact Stack.child_link h.fits (by change 1512 ≤ 3624;decide) p ⟨stackHit,link⟩
    · exact hit.elim (fun out => g.separate p ⟨input,out⟩) (fun stk => g.inputStack p ⟨input,stk⟩)
  refine ⟨{
    cpu := s
    authority := restrict auth (BlsG2Affine.X86_64.scope s)
    pc := h.target
    live := h.live
    codeLoaded := ?_
    codeRights := ?_
    codeValid := table.codeValid
    permissions := restricted _ _
    wx := fun p e t => wx p e.1 t.1
    stackAvailable := h.space (by change 1512 ≤ 3624;decide)
    stackAligned := by rw [h.stack];exact h.aligned
    inputAligned := g.inputAligned
    outputAligned := g.outputAligned
    inputValid := g.input
    outputValid := g.output
    incomingValid := by rw [incoming];exact Stack.link_valid h.fits
    poolValid := table.poolValid
    exponentValid := table.exponentValid
    oneValid := table.oneValid
    inverseAddValid := table.inverseAddValid
    inverseNegateValid := table.inverseNegateValid
    inverseAddMatch := w.inverseAddMatch
    inverseNegateMatch := w.inverseNegateMatch
    poolAligned := table.poolAligned
    exponentAligned := table.exponentAligned
    inputOutput := g.separate
    inputStack := g.inputStack
    outputStack := g.outputStack
    separated := sep
    canonicalTarget := table.canonicalTarget
    canonicalLink := table.canonicalLink
    returnCanonical := by change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true;rw [h.link];exact h.returned
    readInput := read_restricted g.readInput (fun _ r => .inl (.inr (.inr (.inr r))))
    readStack := read_restricted g.readStack (fun _ r => .inr (.inr r))
    writeStack := write_restricted g.writeStack (fun _ r => .inr r)
    writeOutput := write_restricted g.writeOutput (fun _ r => .inl r)
    readIncoming := read_restricted (by rw [incoming];exact (h.access.stack (Stack.link_in h.fits)).1)
      (fun _ r => .inl (.inr (.inr (.inl r))))
    readConstants := fun p hit => ⟨(table.constantRead p hit).1,(table.constantRead p hit).2,.inl (.inr (.inl hit))⟩
    multiplyPoolValid := table.multiplyPoolValid
    multiplyModulus := w.multiplyModulus
    multiplyInverse := w.multiplyInverse
    squarePoolValid := table.squarePoolValid
    squareModulus := w.squareModulus
    squareInverse := w.squareInverse
    exponentMatch := w.exponentMatch
    oneMatch := w.oneMatch
    poolMatch := w.poolMatch
    inverseMatch := w.inverseMatch
    reduced := a.reduced valid },rfl,rfl⟩
  · intro j
    rw [g2_address (show s.rip = g2Base start.rip from h.target)]
    exact h.placed.image (.g2 j)
  · intro j
    apply code_restricted (a := auth)
    · rw [g2_address (show s.rip = g2Base start.rip from h.target)]
      exact h.placed.execute (.g2 j)
    · exact table.codeValid j
    · exact fun _ hit => .inl (.inl ⟨j,hit⟩)

#print axioms ChildEntry.g1_call
#print axioms ChildEntry.g2_call

end Crypto.BlsPairingCheck.X86_64
