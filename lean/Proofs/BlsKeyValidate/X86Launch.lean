import Proofs.BlsKeyValidate.X86Capture
import Proofs.BlsKeyValidatePoint.X86Equal

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace Crypto.BlsKeyValidate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerLink)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.Keccak256 (byteLength)

def pointLink (base : Val) : Val := base + 29#64

def workStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 2712#64, 2712⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩
def imageRegion (adx : Bool) (base : Val) : Region := ⟨base, byteLength (bytes adx)⟩

def codeAt (adx : Bool) (base p : Val) : Prop :=
  (imageRegion adx base).Contains p ∨ BlsKeyValidatePoint.X86_64.codeAt adx (pointBase base) p

def scopeAt (adx : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt adx base p ∨ BlsKeyValidatePoint.X86_64.literalAt adx (pointBase base) p ∨
    (callerInput s).Contains p ∨ (callerLink s).Contains p
  exclusive p := (workStack s).Contains p ∨ (output s).Contains p

structure WrapperResources (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : CodeAuthority (bytes adx) base rights
  loaded : loaded (bytes adx) base s
  room : 2712 ≤ (s.regs.get .rsp).toNat
  write : ∀ p, (workStack s).Contains p → canonical p = true ∧ rights.writable p
  target : canonical (pointBase base) = true

theorem work_valid {s : Cpu} (room : 2712 ≤ (s.regs.get .rsp).toNat) : (workStack s).Valid := by
  unfold workStack Region.Valid
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using room)]
  change (s.regs.get .rsp).toNat - 2712 + 2712 ≤ 2^64
  have bound := (s.regs.get .rsp).isLt
  omega

private theorem capture_access {adx base rights s} (r : WrapperResources adx base rights s) :
    BlsG1Uncompress.X86_64.DataGrants rights capture s := by
  apply capture_grants _ s r.live
  intro i fits p hit
  obtain ⟨j, bound, rfl⟩ := hit
  change j < 8 at bound
  have address : s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      (workStack s).base + BitVec.ofNat 64 (2712 - 8 * (i + 1) + j) := by
    change _ = s.regs.get .rsp - 2712#64 + _
    have count : 2712 - 8 * (i + 1) + 8 * (i + 1) = 2712 := by omega
    have offset := congrArg (BitVec.ofNat 64) count
    rw [BitVec.ofNat_add] at offset ⊢
    bv_omega
  dsimp only
  rw [address]
  exact r.write _ (caller_region_contains_offset (workStack s) (work_valid r.room)
    (2712 - 8 * (i + 1) + j) (by change _ < 2712; omega))

theorem point_call_access {adx base rights s} (r : WrapperResources adx base rights s)
    {t : Cpu} (here : t.rip = base + 24#64)
    (position : t.regs.get .rsp = s.regs.get .rsp - 200#64) :
    PermittedAccesses rights t pointCall [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
  constructor
  · rintro _ ⟨i, bound, rfl⟩
    rw [here, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply r.code.code
    change i < 5 at bound
    cases adx <;> change _ < 66 <;> omega
  · intro a member p held
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, bound, rfl⟩ := held
    have place : t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
        (workStack s).base + BitVec.ofNat 64 (2504 + j) := by
      change _ = s.regs.get .rsp - 2712#64 + _
      rw [position, BitVec.ofNat_add]
      bv_omega
    change j < 8 at bound
    dsimp only
    rw [place]
    exact r.write _ (caller_region_contains_offset (workStack s) (work_valid r.room)
      (2504 + j) (by change _ < 2712; omega))

structure Entered (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = pointBase base
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 208#64
  input : u.regs.get .rdi = s.regs.get .rdi
  scratch : u.regs.get .rsi = s.regs.get .rsp - 200#64
  savedOutput : u.regs.get .rbp = s.regs.get .rsi
  memory : u.mem = (pushedMemory s 6).writeSize .q (s.regs.get .rsp - 208#64) (pointLink base)

def launchTrace (base sp : Val) : List Event :=
  captureEvents base sp ++ [(base + 24#64, pointCall, [⟨true, sp - 208#64, 8⟩])]

theorem launch {adx base rights s} (r : WrapperResources adx base rights s) :
    ∃ u, LinkedReplay (family adx base) rights s (launchTrace base (s.regs.get .rsp)) u ∧ Entered base s u := by
  let ready := execute capture s
  have cap := capture_effect s r.live
  have front := capture_path r.pc r.loaded r.code r.live (capture_access r)
  have here : ready.rip = base + 24#64 := by rw [cap.pc, r.pc]
  have decoded : decodeAt decodeChunk (bytes adx) 24 = some pointCall := by cases adx <;> decide +kernel
  have call := wrapper_step decoded (by decide) here
    (front.keeps_code ⟨r.code.code, r.code.separate⟩ r.loaded)
    (.call _) cap.live rfl (point_call_access r here cap.stack)
  have pushed : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 208#64 := by rw [cap.stack]; bv_omega
  have link : ready.rip + 5#64 = pointLink base := by rw [here, pointLink, BitVec.add_assoc]; rfl
  have target : ready.rip + 5#64 + BitVec.ofInt 64 (-477) = pointBase base := by
    rw [link, pointLink, pointBase, BitVec.add_assoc]
    rfl
  have joined := front.append call
  rw [here, pushed] at joined
  refine ⟨_, joined, ?_⟩
  have run := direct_call ready (BitVec.ofInt 64 (-477)) cap.live (target.symm ▸ r.target)
  change Entered base s (step ⟨.call (.rel (BitVec.ofInt 64 (-477))), 5⟩ ready)
  rw [run, target, link]
  constructor <;> simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Size.bytes, Regs.get_set_same, Regs.get_set_ne, pushed, cap.input, cap.outputSaved,
    cap.scratch, cap.stack, cap.memory, cap.live, ready]
  all_goals simp [Cpu.writeMem, cap.memory, BitVec.sub_sub]

end Crypto.BlsKeyValidate.X86_64
