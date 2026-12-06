import Proofs.Ed25519PublicKey.X86CallerEncodeDispatch
import Proofs.Ed25519PublicKey.X86CallerFieldAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack step_mov)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded decodeAt)

private theorem encoderPrologueOffset (s : Cpu) (i j : Nat) (bound : i < 6) :
    s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      callerStack s 104#64 + BitVec.ofNat 64 (152 - 8 * (i + 1) + j) := by
  rw [callerStack, BitVec.sub_sub, ← show BitVec.ofNat 64 152 = 48#64 + 104#64 from rfl,
    BitVec.ofNat_add, ← BitVec.add_assoc]
  have distance : BitVec.ofNat 64 152 - BitVec.ofNat 64 (8 * (i + 1)) =
      BitVec.ofNat 64 (152 - 8 * (i + 1)) := BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  rw [← distance, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 (8 * (i + 1))),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

structure EncodeEntryMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  image : loaded encodeImage base s
  code : CodeAuthority encodeImage base auth
  stack : FieldWriteBytes auth (callerStack s 104#64) 152

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem encodeEntry_fromMemory {base auth s} (entry : EncodeEntryMemory base auth s) :
    EncodeAccess base auth s encodeSave := by
  have grants := callerEnter_granted (auth := auth) 104#64 4 entry.live (fun i n p inside => by
    obtain ⟨j, fit, eq⟩ := inside
    change j < 8 at fit
    subst p
    rw [encoderPrologueOffset s i j n]
    exact entry.stack _ (by omega))
  have saved : (encodeSaved s).ms = none := by
    rw [show encodeSaved s = _ from Crypto.Poly1305.X86_64.caller_enter_execution s 104#64 4 entry.live]
    exact entry.live
  exact fragmentPlacement_fromText (off := 0) (by decide +kernel)
    (by rw [BitVec.add_zero]; exact entry.pc) entry.image entry.code grants saved

def encoderArgumentOffset (call : EncodeCall) :=
  call.offset - (call.args.map Instr.len).sum

private theorem encoderArgumentShape (call : EncodeCall) :
    checkedFragment pointDecode encodeImage (encoderArgumentOffset call) call.args = true ∧
    encoderArgumentOffset call + (call.args.map Instr.len).sum = call.offset ∧
    call.offset + 5 < Crypto.Keccak256.byteLength encodeImage := by
  cases call <;> decide +kernel

private theorem encoderArgs_noData (call : EncodeCall) (s : Cpu) (auth : Authority) :
    observedDataGrants auth call.args s := by
  cases call
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem encoderMov_control (s : Cpu) (dst src : GPR) (live : s.ms = none) (safe : dst ≠ .rsp) :
    let out := step (encoderMov dst src) s
    out.rip = s.rip + BitVec.ofNat 64 (encoderMov dst src).len ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  have effect := Crypto.Poly1305.X86_64.move_effect s dst src live
  change let out := step (Crypto.Poly1305.X86_64.move dst src) s
    out.rip = _ ∧ out.regs.get .rsp = _ ∧ out.ms = _
  simp only [effect, Regs.get_set_ne _ _ _ _ safe, encoderMov, live, and_self]

private theorem encoderLea_control (s : Cpu) (dst : GPR) (addr : Ea) (len : Nat)
    (live : s.ms = none) (safe : dst ≠ .rsp) (unlocked : addr.lock = false) :
    let inst : Instr := ⟨.lea .q dst addr, len⟩
    let out := step inst s
    out.rip = s.rip + BitVec.ofNat 64 inst.len ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  change let out := step ⟨.lea .q dst addr, len⟩ s
    out.rip = _ ∧ out.regs.get .rsp = _ ∧ out.ms = _
  simp only [step_lea .q dst addr live unlocked, Regs.get_set_ne _ _ _ _ safe, live, and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem encoderArg_control (call : EncodeCall) (i : Instr) (seen : i ∈ call.args) (s : Cpu)
    (live : s.ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧
      (step i s).regs.get .rsp = s.regs.get .rsp ∧ (step i s).ms = none := by
  cases call with
  | power =>
    simp only [EncodeCall.args, encodePowerArgs, List.mem_cons, List.mem_nil_iff, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl
    · exact encoderMov_control s .rbx .rdi live (by decide)
    · exact encoderMov_control s .rbp .rsi live (by decide)
    · exact encoderLea_control s .rdi {base := some .rbp, disp := 64#64} 4 live (by decide) rfl
    · exact encoderLea_control s .rsi {ripRel := true, disp := 2337#64} 7 live (by decide) rfl
    · exact encoderMov_control s .rdx .rsp live (by decide)
  | affineX =>
    simp only [EncodeCall.args, encodeXArgs, List.mem_cons, List.mem_nil_iff, or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact encoderLea_control s .rdi {base := some .rsp, disp := 32#64} 5 live (by decide) rfl
    · exact encoderMov_control s .rsi .rbp live (by decide)
    · exact encoderMov_control s .rdx .rsp live (by decide)
  | affineY =>
    simp only [EncodeCall.args, encodeYArgs, List.mem_cons, List.mem_nil_iff, or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact encoderLea_control s .rdi {base := some .rsp, disp := 64#64} 5 live (by decide) rfl
    · exact encoderLea_control s .rsi {base := some .rbp, disp := 32#64} 4 live (by decide) rfl
    · exact encoderMov_control s .rdx .rsp live (by decide)
  | freezeX =>
    simp only [EncodeCall.args, encodeFreezeArgs, List.mem_cons, List.mem_nil_iff, or_false] at seen
    rcases seen with rfl | rfl
    · exact encoderLea_control s .rdi {base := some .rsp, disp := 32#64} 5 live (by decide) rfl
    · exact encoderLea_control s .rsi {base := some .rsp, disp := 32#64} 5 live (by decide) rfl
  | freezeY =>
    simp only [EncodeCall.args, encodeFreezeArgs, List.mem_cons, List.mem_nil_iff, or_false] at seen
    rcases seen with rfl | rfl
    · exact encoderLea_control s .rdi {base := some .rsp, disp := 64#64} 5 live (by decide) rfl
    · exact encoderLea_control s .rsi {base := some .rsp, disp := 64#64} 5 live (by decide) rfl

private theorem encoderArgs_cursor (call : EncodeCall) (s : Cpu) (live : s.ms = none) :
    let ready := encodeCallReady call s
    ready.rip = s.rip + BitVec.ofNat 64 (call.args.map Instr.len).sum ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none := by
  have chain (code : List Instr) (s : Cpu) (live : s.ms = none) (member : ∀ i ∈ code, i ∈ call.args) :
      (run code s).rip = s.rip + BitVec.ofNat 64 (code.map Instr.len).sum ∧
        (run code s).regs.get .rsp = s.regs.get .rsp ∧ (run code s).ms = none := by
    induction code generalizing s with
    | nil => exact ⟨by simp [run], rfl, live⟩
    | cons i tail ih =>
      have head := encoderArg_control call i (member i (by simp)) s live
      have rest := ih (step i s) head.2.2 (fun j h => member j (List.mem_cons_of_mem _ h))
      refine ⟨?_, rest.2.1.trans head.2.1, rest.2.2⟩
      change (run tail (step i s)).rip = _
      rw [rest.1, head.1, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
  exact chain call.args s live (fun _ h => h)

structure CallerEncodeBranch (call : EncodeCall) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  args : EncodeAccess base auth s call.args
  direct : SeedCallPlacement encodeImage base auth (encodeCallReady call s) call.offset call.disp
  native : MachineSeedCallView pointDecode encodeImage base auth (encodeCallReady call s)
    (encodeCallEntry call s) call.disp
  target : (encodeCallEntry call s).rip = base + call.target
  stack : (encodeCallEntry call s).regs.get .rsp = s.regs.get .rsp - 8#64
  link : (encodeCallEntry call s).mem.readSize .q ((encodeCallEntry call s).regs.get .rsp) =
    base + BitVec.ofNat 64 (call.offset + 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerEncoderBranch_fromMemory {call base auth s}
    (image : loaded encodeImage base s) (code : CodeAuthority encodeImage base auth)
    (pc : s.rip = base + BitVec.ofNat 64 (encoderArgumentOffset call)) (live : s.ms = none)
    (stack : FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8)
    (target : canonical (base + call.target) = true) :
    CallerEncodeBranch call base auth s := by
  let ready := encodeCallReady call s
  let entered := encodeCallEntry call s
  have checked := encoderArgumentShape call
  have cursor := encoderArgs_cursor call s live
  have placed := fragmentPlacement_fromText checked.1 pc image code (encoderArgs_noData call s auth) cursor.2.2
  have readyPC : ready.rip = base + BitVec.ofNat 64 call.offset := by
    rw [show ready.rip = _ from cursor.1, pc, BitVec.add_assoc, ← BitVec.ofNat_add, checked.2.1]
  have jump : ready.rip + 5#64 + call.disp = base + call.target := by
    rw [readyPC, BitVec.add_assoc base, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add,
      BitVec.add_assoc, EncodeCall.disp, BitVec.add_comm (BitVec.ofNat 64 (call.offset + 5)), BitVec.sub_add_cancel]
  have link : SeedCallPlacement encodeImage base auth ready call.offset call.disp := by
    refine ⟨readyPC, fragment_keepsText placed code image, cursor.2.2, ⟨?_, ?_⟩, jump.symm ▸ target⟩
    · rintro p ⟨j, fit, equal⟩
      change j < 5 at fit
      subst p
      rw [readyPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by have h := checked.2.2; omega)
    · intro event member p region
      unfold seedCallAccess at member
      rw [List.mem_singleton] at member
      subst event
      obtain ⟨j, fit, eq⟩ := region
      change j < 8 at fit
      subst p
      rw [show ready.regs.get .rsp = _ from cursor.2.1]
      exact stack j fit
  have native : MachineSeedCallView pointDecode encodeImage base auth ready entered call.disp :=
    machineSeedCall_replays pointDecode encodeImage base auth _ _ _ (by cases call <;> decide) (by cases call <;> decide +kernel) link
  have actual : entered.mem.readSize .q (entered.regs.get .rsp) = base + BitVec.ofNat 64 (call.offset + 5) := by
    rw [show entered.mem.readSize .q (entered.regs.get .rsp) = _ from native.returnWord, readyPC, BitVec.add_assoc,
      ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact ⟨placed, link, native, native.pc.trans jump, native.stack.trans (congrArg (· - 8#64) cursor.2.1), actual⟩

end Crypto.Ed25519.PublicKey.X86_64
