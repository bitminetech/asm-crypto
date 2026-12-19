import Proofs.BlsPairingCheck.X86MulBounds
import Proofs.BlsPairingCheck.X86Travel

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

open Crypto.BlsFp12MulStandard.X86_64 in
structure MulValues (cpu : X86.Cpu) (mem : X86.Mem) : Prop where
  arithmeticMatch : ∀ op, readLimbs mem (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : mem.readSize .q ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localMatch : ∀ op, readLimbs mem (localPool cpu op).base = modulusWords

open Crypto.BlsFp12MulStandard.X86_64 in
structure MulTable (start cpu : X86.Cpu) (auth : Authority) (l : BlsPairingCheck.Layout) : Prop where
  codeValid : ∀ i : BlsFp12MulStandard.X86_64.Image, (i.region cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  localExtent : ∀ op, (localPool cpu op).Valid
  localAligned : ∀ op, (localPool cpu op).base.toNat % 8 = 0
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 (mulBase start.rip)) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 (mulBase start.rip)) = true
  code : ∀ p, internal l (X86_64.stack start).full p → ¬(∃ j : BlsFp12MulStandard.X86_64.Image, (j.region cpu).Contains p)
  constant : ∀ p, internal l (X86_64.stack start).full p → ¬constants cpu p
  constantRead : ∀ p, constants cpu p → canonical p = true ∧ auth.readable p
  values : ∀ n : X86.Mem, (∀ p, constants cpu p → (byteView n).cells p = (memory start).cells p) →
    MulValues cpu n

open Crypto.BlsMillerLoop (Acc)
open EthLib.Cryptography.Bls (Fp12)
theorem ChildEntry.mul_call {f v : Fp12} (h : ChildEntry start auth l i k .mul s)
    (left : Acc (memory s) l.work f) (right : Acc (memory s) l.queue v)
    (table : MulTable start s auth l)
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (wx : ∀ p, auth.executable p → ¬auth.writable p) :
    ∃ c : BlsFp12MulStandard.X86_64.Invocation (mulBase start.rip), c.cpu = s ∧ c.authority = restrict auth (BlsFp12MulStandard.X86_64.scope s) := by
  have incoming : BlsFp12MulStandard.X86_64.incoming s = (stack start).returnSlot := by
    rw [BlsFp12MulStandard.X86_64.incoming,h.stack]
    rfl
  have a : MulArgs l s := h.args
  obtain ⟨g,b⟩ := h.mul_bounds
  have w := table.values s.mem (fun p hit => kept p (fun v => table.constant p v hit))
  have sep (p : Word) (hit : (BlsFp12MulStandard.X86_64.scope s).exclusive p) :
      ¬(BlsFp12MulStandard.X86_64.scope s).shared p := by
    have inside := h.mul_writes p hit
    rintro (code|constant|link|input)
    · exact table.code p inside code
    · exact table.constant p inside constant
    · rw [incoming] at link
      rcases hit with out | stackHit
      · rw [a.areas.2.2] at out
        exact h.access.frame.scratchStack p ⟨Stack.link_in h.fits p link,
          h.access.frame.temp_in p out⟩
      · rw [mul_stack,h.stack] at stackHit
        exact Stack.child_link h.fits (by change 2920 ≤ 3624;decide) p ⟨stackHit,link⟩
    · rcases input with x | y
      · exact hit.elim (fun out => g.separate p ⟨x,out⟩) (fun stk => g.inputStack p ⟨x,stk⟩)
      · exact hit.elim (fun out => b.separate p ⟨y,out⟩) (fun stk => b.inputStack p ⟨y,stk⟩)
  refine ⟨{
    cpu := s
    authority := restrict auth (BlsFp12MulStandard.X86_64.scope s)
    pc := h.target
    live := h.live
    codeLoaded := ?_
    codeRights := ?_
    codeValid := table.codeValid
    permissions := restricted _ _
    wx := fun p e t => wx p e.1 t.1
    stackAvailable := h.space (by change 2920 ≤ 3624;decide)
    stackAligned := by rw [h.stack];exact h.aligned
    inputAligned := g.inputAligned
    otherAligned := b.inputAligned
    outputAligned := g.outputAligned
    inputValid := g.input
    otherValid := b.input
    outputValid := g.output
    incomingValid := by rw [incoming];exact Stack.link_valid h.fits
    arithmeticValid := table.arithmeticValid
    arithmeticMatch := w.arithmeticMatch
    arithmeticInverse := w.arithmeticInverse
    localExtent := table.localExtent
    localAligned := table.localAligned
    localMatch := w.localMatch
    inputOutput := g.separate
    otherOutput := b.separate
    inputStack := g.inputStack
    otherStack := b.inputStack
    outputStack := g.outputStack
    separated := sep
    canonicalTarget := table.canonicalTarget
    canonicalLink := table.canonicalLink
    returnCanonical := by change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true;rw [h.link];exact h.returned
    readInput := read_restricted g.readInput (fun _ r => .inl (.inr (.inr (.inr (.inl r)))))
    readOther := read_restricted b.readInput (fun _ r => .inl (.inr (.inr (.inr (.inr r)))))
    readStack := read_restricted g.readStack (fun _ r => .inr (.inr r))
    writeStack := write_restricted g.writeStack (fun _ r => .inr r)
    readOutput := read_restricted g.readOutput (fun _ r => .inr (.inl r))
    writeOutput := write_restricted g.writeOutput (fun _ r => .inl r)
    readIncoming := read_restricted (by rw [incoming];exact (h.access.stack (Stack.link_in h.fits)).1)
      (fun _ r => .inl (.inr (.inr (.inl r))))
    readConstants := fun p hit => ⟨(table.constantRead p hit).1,(table.constantRead p hit).2,.inl (.inr (.inl hit))⟩
    canonicalInput := a.canonical_input left
    canonicalOther := a.canonical_other right },rfl,rfl⟩
  · intro j
    rw [mul_address (show s.rip = mulBase start.rip from h.target)]
    exact h.placed.image (.mul j)
  · intro j
    apply code_restricted (a := auth)
    · rw [mul_address (show s.rip = mulBase start.rip from h.target)]
      exact h.placed.execute (.mul j)
    · exact table.codeValid j
    · exact fun _ hit => .inl (.inl ⟨j,hit⟩)

#print axioms ChildEntry.mul_call

end Crypto.BlsPairingCheck.X86_64
