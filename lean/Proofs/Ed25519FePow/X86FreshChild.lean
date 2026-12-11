import Proofs.Ed25519FePow.X86FreshContract

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.SHA512Block.X86_64 (SeedCallPlacement seedCall seedCallAccess)
open Crypto.Ed25519.FeMul.X86_64 (argumentPermutation permutation_facts serial_effect)
open Crypto.X25519.Mul.X86_64 (stackBase SpanOutside inputRights)
open Crypto.X25519.Add.X86_64 (memoryWords)

structure ChildSite {base : Val} (c : Call base) (square : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (mulArgPC square)
  stack : s.regs.get .rsp = localStack c.cpu
  live : s.ms = none
  wrapper : loaded instructions base s

private theorem site_offset (square : Bool) :
    BitVec.ofNat 64 (mulArgPC square) + (if square then 15#64 else 13#64) =
      BitVec.ofNat 64 (mulCallPC square) := by cases square <;> decide +kernel

private theorem target_offset (square : Bool) :
    BitVec.ofNat 64 (mulCallPC square) + 5#64 + mulDisp square =
      BitVec.ofNat 64 multiplierOffset := by cases square <;> decide +kernel

private theorem codeOffsetFits (square : Bool) :
    mulCallPC square + 5 ≤ byteLength instructions := by cases square <;> decide +kernel

theorem ChildSite.callPlacement {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s) :
    SeedCallPlacement instructions base c.auth (mulSite square s) (mulCallPC square) (mulDisp square) := by
  have args := mulSite_arguments square s h.live
  have atCall : (mulSite square s).rip = base + BitVec.ofNat 64 (mulCallPC square) := by
    rw [args.pc, h.pc, BitVec.add_assoc, site_offset]
  refine ⟨atCall, ?_, args.live, ⟨?_, ?_⟩, ?_⟩
  · intro j within
    rw [args.memory]
    exact h.wrapper j within
  · intro p hit
    obtain ⟨j, within, rfl⟩ := hit
    change j < 5 at within
    rw [atCall, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code (mulCallPC square + j) (by have := codeOffsetFits square; omega)
  · intro a member p hit
    rw [seedCallAccess, List.mem_singleton] at member
    subst a
    have pointer : (mulSite square s).regs.get .rsp - 8#64 =
        (stackArea c.cpu).base + BitVec.ofNat 64 72 := by
      rw [args.stack, h.stack, localStack]
      bv_omega
    change (canonical p = true ∧ c.auth.writable p)
    exact c.stackData true 72 8 (by decide) p (by
      obtain ⟨j, fits, atByte⟩ := hit
      exact ⟨j, fits, by simpa only [pointer] using atByte⟩)
  · rw [atCall, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (mulCallPC square)), target_offset]
    exact c.childCanonical

structure ChildFacts (square : Bool) (s : Cpu) : Prop where
  stack : (mulEntry square s).regs.get .rsp = s.regs.get .rsp - 8#64
  left : (mulEntry square s).regs.get .rdi = s.regs.get .rsp + leftOffset square
  right : (mulEntry square s).regs.get .rsi = s.regs.get .rsp + rightOffset square
  output : (mulEntry square s).regs.get .rdx = s.regs.get .rsp + resultOffset square
  memory : (mulEntry square s).mem =
    s.mem.writeSize .q (s.regs.get .rsp - 8#64) ((mulSite square s).rip + 5#64)
  live : (mulEntry square s).ms = none

theorem ChildSite.childFacts {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s) : ChildFacts square s := by
  have args := mulSite_arguments square s h.live
  have readiness := h.callPlacement
  have native := direct_call (mulSite square s) (mulDisp square) args.live readiness.canonical
  have effect : mulEntry square s = _ := native
  constructor <;> simp (config := {decide := true}) [effect, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne, Value.trunc_q, args.stack, args.left, args.right, args.result,
    args.memory, args.live]

private theorem local_separation (square : Bool) (offset : Val)
    (which : offset = leftOffset square ∨ offset = rightOffset square) :
    SpanOutside (80#64 + offset) 0#64 := by
  intro i j
  have bounds : 8 * i.val + j.val < 32 := by have := i.isLt; have := j.isLt; omega
  rcases which with rfl | rfl <;> cases square <;>
    simp only [leftOffset, rightOffset, Bool.false_eq_true, if_false, if_true, BitVec.sub_zero] <;>
    first
    | change 64 ≤ (BitVec.ofNat 64 144 + BitVec.ofNat 64 (8 * i.val + j.val)).toNat
    | change 64 ≤ (BitVec.ofNat 64 112 + BitVec.ofNat 64 (8 * i.val + j.val)).toNat
    | change 64 ≤ (BitVec.ofNat 64 80 + BitVec.ofNat 64 (8 * i.val + j.val)).toNat
  all_goals rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem return_separation (square : Bool) :
    ∀ i : Fin 8, 32 ≤ (72#64 + BitVec.ofNat 64 i.val - (80#64 + resultOffset square)).toNat := by
  cases square <;> decide +kernel

private theorem local_offset_add (s : Cpu) (offset : Val) :
    localStack s + offset = (stackArea s).base + (80#64 + offset) := by
  rw [localStack, BitVec.add_assoc]

private theorem stackWord {base : Val} (c : Call base) (write : Bool) (off : Nat)
    (fits : off + 32 ≤ 232) (i : Fin 4) :
    Crypto.Poly1305.X86_64.DataPermitted c.auth
      ⟨write, (stackArea c.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 (i.val * 8), 8⟩ := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.stackData write (off + i.val * 8) 8 (by have := i.isLt; omega)

theorem ChildSite.grants {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s) : ChildGrants c.auth (mulEntry square s) := by
  let t := mulEntry square s
  let q := execute argumentPermutation t
  let floor := (stackArea c.cpu).base
  have facts := h.childFacts
  obtain ⟨mm, ss, _, dest, lhs, rhs⟩ := permutation_facts t facts.live
  have link : q.regs.get .rsp = floor + 72#64 := by
    rw [show q.regs.get .rsp = _ from ss, facts.stack, h.stack, localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bottom : stackBase q = floor := by
    unfold stackBase
    rw [link]
    bv_omega
  have left : q.regs.get .rsi = floor + (80#64 + leftOffset square) := by
    rw [show q.regs.get .rsi = _ from lhs, facts.left, h.stack, local_offset_add]
  have right : q.regs.get .rdx = floor + (80#64 + rightOffset square) := by
    rw [show q.regs.get .rdx = _ from rhs, facts.right, h.stack, local_offset_add]
  have out : q.regs.get .rdi = floor + (80#64 + resultOffset square) := by
    rw [show q.regs.get .rdi = _ from dest, facts.output, h.stack, local_offset_add]
  refine ⟨facts.live, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold inputRights
    rw [left, right]
    constructor
    · intro i
      cases square
      · exact stackWord c false 144 (by decide) i
      · exact stackWord c false 112 (by decide) i
    · intro i
      cases square
      · exact stackWord c false 80 (by decide) i
      · exact stackWord c false 112 (by decide) i
  · intro i
    rw [bottom]
    exact c.stackData false (i.val * 8) 8 (by have := i.isLt; omega)
  · intro i
    rw [bottom]
    exact c.stackData true (i.val * 8) 8 (by have := i.isLt; omega)
  · intro i
    rw [out]
    cases square
    · exact stackWord c true 112 (by decide) i
    · exact stackWord c true 144 (by decide) i
  · rw [link]
    exact c.stackData false 72 8 (by decide)
  · rw [left, bottom]
    intro i j
    rw [BitVec.add_assoc, BitVec.add_comm floor, BitVec.add_sub_cancel]
    simpa using local_separation square (leftOffset square) (.inl rfl) i j
  · rw [right, bottom]
    intro i j
    rw [BitVec.add_assoc, BitVec.add_comm floor, BitVec.add_sub_cancel]
    simpa using local_separation square (rightOffset square) (.inr rfl) i j
  · have call := mulEntry_replays square base c.auth s h.callPlacement
    rw [show q.mem = _ from mm, show q.regs.get .rsp = _ from ss, call.returnWord,
      h.callPlacement.site, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
    exact c.wrapCanonical _ (by
      have fits := codeOffsetFits square
      cases square <;> decide +kernel)
  · rw [link, out]
    intro i
    rw [BitVec.add_assoc, bv_add_sub_add_left]
    exact return_separation square i

end Crypto.Ed25519.FePow.X86_64
