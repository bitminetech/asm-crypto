import Proofs.X25519Invert.X86Operands
import Proofs.X25519MulStandard.X86Frame

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_delta)
open Crypto.X86_64 (DataByte Event savedReg platformState)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X25519.Mul.Standard.X86_64 (SerialResult SpanOutside stackBase publicEvents replay_observes)

structure CodeRights (base : Val) (authority : Authority) : Prop where
  caller : CodeAuthority instructions base authority
  multiply : CodeAuthority mulInstructions (base + BitVec.ofNat 64 multiplyOffset) authority

theorem CallSite.span (site : CallSite) {s : Cpu} (args : CalleeArgs site s)
    (input : SpanOutside (s.regs.get .r13) (s.regs.get .rsp - 80#64)) :
    SpanOutside ((site.callee s).regs.get .rsi) (stackBase (site.callee s)) ∧
    SpanOutside ((site.callee s).regs.get .rdi) (stackBase (site.callee s)) := by
  have general (p : Val) (d : Nat) (fits : d < 64) :
      SpanOutside (p + BitVec.ofNat 64 d) (p - 80#64) := by
    intro i j
    have off : 80 + d + (8 * i.val + j.val) < 2^64 := by have := i.isLt; have := j.isLt; omega
    have shape : (p + BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i.val + j.val)) - (p - 80#64) =
        (80#64 + BitVec.ofNat 64 d) + BitVec.ofNat 64 (8 * i.val + j.val) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        _ = (p + -p) + (80#64 + BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i.val + j.val)) := by ac_rfl
        _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
    rw [shape, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt off]
    omega
  rw [args.left, args.right, args.scratch]
  cases site
  · exact ⟨general _ 32 (by decide), general _ 32 (by decide)⟩
  · exact ⟨input, by simpa only [CallSite.leftOffset, BitVec.add_zero] using (general (s.regs.get .rsp) 0 (by decide))⟩

private theorem link_delta (p b : BitVec 64) : (p - 8#64 + b) - (p + 32#64) = b - 40#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (p + -p) + (b + (-8#64 + -32#64)) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]; rfl

private theorem CallSite.link_outside (site : CallSite) {s : Cpu} (args : CalleeArgs site s) :
    ∀ i : Fin 8, 32 ≤ ((site.callee s).regs.get .rsp + BitVec.ofNat 64 i.val - (site.callee s).regs.get .rdx).toNat := by
  intro i
  rw [args.stack, args.dst]
  have index : (BitVec.ofNat 64 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  cases site with
  | square =>
    simp only [CallSite.destOffset, BitVec.add_zero]
    rw [show s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i.val - s.regs.get .rsp =
        BitVec.ofNat 64 i.val - 8#64 by
          simp only [BitVec.sub_eq_add_neg]
          rw [show s.regs.get .rsp + -8#64 + BitVec.ofNat 64 i.val + -(s.regs.get .rsp) =
            (s.regs.get .rsp + -(s.regs.get .rsp)) + (BitVec.ofNat 64 i.val + -8#64) by ac_rfl]
          simp [BitVec.add_neg_eq_sub]]
    rw [BitVec.toNat_sub, index]
    change 32 ≤ (2^64 - 8 + i.val) % 2^64
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega : 2^64 - 8 + i.val < 2^64)]
    omega
  | multiply =>
    change 32 ≤ ((s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i.val) - (s.regs.get .rsp + 32#64)).toNat
    rw [link_delta, BitVec.toNat_sub, index]
    change 32 ≤ (2^64 - 40 + i.val) % 2^64
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega : 2^64 - 40 + i.val < 2^64)]
    omega

def CallSite.events (site : CallSite) (s : Cpu) : List Event :=
  let prep := site.prepare s
  publicEvents site.setup s ++
    ((prep.rip, site.instruction, [⟨true, prep.regs.get .rsp - 8#64, 8⟩]) :: publicEvents mulProgram (site.callee s))

set_option maxRecDepth 8192 in
theorem CallSite.execute_product (site : CallSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.prepareOffset) (live : s.ms = none)
    (caller : loaded instructions base s) (callee : loaded mulInstructions (base + BitVec.ofNat 64 multiplyOffset) s)
    (rights : CodeRights base authority) (grants : StackGrants authority s)
    (input : SpanOutside (s.regs.get .r13) (s.regs.get .rsp - 80#64)) :
    LinkedReplay base authority s (site.events s) (site.product s) ∧
      SerialResult (site.callee s) (site.product s) ∧ (site.product s).rip = base + BitVec.ofNat 64 site.offset + 5#64 ∧
      (∀ i : Fin 6, (site.product s).regs.get (savedReg i) = s.regs.get (savedReg i)) := by
  let prep := site.prepare s
  let entered := site.callee s
  have prepPC := site.prepare_pc live pc
  obtain ⟨_, ready, _, regs⟩ := site.prepare_effect s live
  have first := fragment_replay_observed site.prepare_checked pc caller rights.caller (site.prepare_grants authority s) ready
  have code := first.keeps_code rights.caller caller
  have target : canonical (base + BitVec.ofNat 64 multiplyOffset) = true := by
    have h := (rights.multiply.code 0 (by decide +kernel)).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have ret : canonical (prep.rip + 5#64) = true := by
    change canonical ((site.prepare s).rip + 5#64) = true
    rw [prepPC, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 by rfl, ← BitVec.ofNat_add]
    exact (rights.caller.code (site.offset + 5) (by cases site <;> decide +kernel)).1
  have args := site.arguments live pc target
  have codeSite := site.fetched prepPC code
  have stack : prep.regs.get .rsp = s.regs.get .rsp := by simp (config := {decide := true}) [prep, regs]
  have rightsCall : PermittedAccesses authority prep site.instruction [⟨true, prep.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · intro p hit
      obtain ⟨j, inside, rfl⟩ := hit
      change j < 5 at inside
      change (canonical ((site.prepare s).rip + BitVec.ofNat 64 j) = true ∧ _)
      rw [prepPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      have size : Crypto.Keccak256.byteLength instructions = 221 := by decide +kernel
      exact rights.caller.code _ (by rw [size]; cases site <;> simp [CallSite.offset] <;> omega)
    · intro a member p hit
      have same := List.mem_singleton.mp member
      subst a
      rw [stack] at hit
      exact grants.linkWrite p hit
  have call : LinkedReplay base authority prep [(prep.rip, site.instruction, [⟨true, prep.regs.get .rsp - 8#64, 8⟩])] entered :=
    .step ready (.invert codeSite) (.directCall site.displacement rfl) rfl rightsCall (.nil _)
  have start := first.append call
  obtain ⟨_, ⟨_, body⟩, serial, _, back⟩ := site.multiplyReplay prepPC ready code target ret
    (start.keeps_code rights.multiply callee) rights.multiply (site.callee_grants args grants)
    (site.span args input).1 (site.span args input).2 (site.link_outside args)
  have bodyCanonical := replay_observes body
  rw [bodyCanonical] at body
  refine ⟨?_, serial, back.trans (congrArg (· + 5#64) prepPC), ?_⟩
  · unfold CallSite.events
    change LinkedReplay base authority s
      (publicEvents site.setup s ++ ([(prep.rip, site.instruction, [⟨true, prep.regs.get .rsp - 8#64, 8⟩])] ++
        publicEvents mulProgram entered)) (site.product s)
    rw [← List.append_assoc]
    exact start.append (of_multiply body)
  intro i
  have saved := (Crypto.X25519.Mul.Standard.X86_64.program_frame body).1 i
  have enteredRegs := site.enter_effect prepPC ready target
  have keeps : (site.callee s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    change (site.enter (site.prepare s)).regs.get (savedReg i) = _
    rw [enteredRegs]
    fin_cases i <;> simp (config := {decide := true}) [savedReg, regs]
  exact saved.trans keeps

end Crypto.X25519.Invert.X86_64
