import Proofs.BlsMiller.X86Stack
import Proofs.BlsMillerDouble.X86Site
import Proofs.BlsMillerDouble.X86Original
import Proofs.BlsMillerDouble.X86Return

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapperEvents)
open Crypto.BlsG2Add.X86_64 (linkRegion CanRead)
open Crypto.BlsMiller (saves)
open Crypto.BlsMiller.X86_64 (Path Context arithmeticPool checkFragment wrapper_replay
  push_grants pop_grants Returned)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.HMACSHA256.X86_64 (returnSlots returnCode releaseFrame release_step)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)

variable [FeatureProfile]

theorem checked_frame : checkFragment false 0 capture = true ∧
    checkFragment false 963 release = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

structure Entry (s : Cpu) (a : Authority) : Prop where
  ctx : Context false s a (locations s) 824 s
  live : s.ms = none
  aligned : (arithmeticPool false s .multiply).base.toNat % 8 = 0
  link : CanRead (linkRegion s) a
  target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {s u : Cpu} {a : Authority}

theorem Entry.saved (e : Entry s a) (p : Val) (hit : (⟨s.regs.get .rsp - 48#64,48⟩ : Region).Contains p) :
    ((locations s).stack 824).Contains p :=
  (partition s).inside e.ctx.bounds.space.toExtents p ((saves_exact s).symm ▸ hit)

theorem Entry.capture_grants (e : Entry s a) : DataGrants a capture s := by
  rw [capture,data_grants_append,callerEnter,data_grants_append]
  refine ⟨⟨push_grants _ _ _ e.live ?_, ⟨⟨[],rfl,by simp⟩,trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have addr : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (40 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
      omega
    rw [addr]
    have valid := (partition s).valid e.ctx.bounds.space.toExtents
    rw [saves_exact] at valid
    exact e.ctx.memory.writes _ (.inr (.inr (e.saved _
      (caller_region_contains_offset _ valid _ (by change 40 - i + j < 48; omega)))))
  · exact ⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,trivial⟩⟩⟩⟩

def captured (s : Cpu) := execute capture s

theorem Entry.begin_path (e : Entry s a) :
    Path false s a s (wrapperEvents capture s) (captured s) ∧
    Ready s a (locations s) 824 (captured s) 29 ∧
    (wrapperEvents capture s).length = capture.length := by
  have cap : Captured s (captured s) := capture_effect s e.live
  have live := cap.live.trans e.live
  have pc : s.rip = s.rip + BitVec.ofNat 64 0 := by simp
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay checked_frame.1 pc
    (e.ctx.code (.piece .main ())) (e.ctx.codeRights (.piece .main ())) e.capture_grants live
  refine ⟨?_,⟨?_,e.aligned,cap.pointers,cap.pc,live⟩,len⟩
  · rw [← List.append_nil (wrapperEvents capture s)]
    exact Path.piece .main run (.nil _)
  · apply e.ctx.advance
    intro p no
    have valid := (partition s).valid e.ctx.bounds.space.toExtents
    rw [saves_exact] at valid
    have dist := caller_outside_delta _ valid p (fun hit => no (.inr (.inr (e.saved p hit))))
    rw [cap.memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
    have h := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p dist
    simp only [byteView,Arm64.Memory.ofFn,h]

theorem Entry.release_grants (e : Entry s a) (live : u.ms = none)
    (sp : u.regs.get .rsp = (locations s).work) : DataGrants a release u := by
  change DataGrants a (zeroStatus :: returnCode 776#64 7) u
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [clear_effect _ live]
  unfold returnCode
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [release_step _ _ _ (show (cleared u).ms = none from live)]
  apply pop_grants a _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have stack : (releaseFrame (cleared u) 776#64 7).regs.get .rsp = s.regs.get .rsp - 48#64 := by
    rw [releaseFrame,Regs.get_set_same]
    change u.regs.get .rsp + 776#64 = _
    rw [sp]
    change s.regs.get .rsp - 824#64 + 776#64 = _
    bv_omega
  rw [stack]
  by_cases held : i < 48
  · have valid := (partition s).valid e.ctx.bounds.space.toExtents
    rw [saves_exact] at valid
    exact e.ctx.memory.reads _ (.inr (.inr (e.saved _ (caller_region_contains_offset _ valid _ held))))
  · have addr : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i =
        (linkRegion s).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [linkRegion,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
      omega
    rw [addr]
    exact e.link _ (caller_region_contains_offset _ e.ctx.bounds.linkValid _ (by change i - 48 < 8; omega))

structure Exit (s : Cpu) (a : Authority) (u : Cpu) : Prop where
  ctx : Context false s a (locations s) 824 u
  live : u.ms = none
  pc : u.rip = s.rip + 963#64
  stack : u.regs.get .rsp = (locations s).work
  link : u.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ p, (saves (locations s) 824 48).Contains p →
    (byteView u.mem).cells p = (byteView (captured s).mem).cells p

theorem Exit.finish (x : Exit s a u) (e : Entry s a) :
    let out := execute release u
    Path false s a u (wrapperEvents release u) out ∧ Returned s u out ∧
      (wrapperEvents release u).length = release.length := by
  have words := saved_words e.ctx.bounds.space.toExtents (capture_effect s e.live) x.saved
  have done := return_effect s u x.live x.stack x.link e.target words
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay checked_frame.2 x.pc
    (x.ctx.code (.piece .main ())) (x.ctx.codeRights (.piece .main ()))
    (e.release_grants x.live x.stack) done.live
  refine ⟨?_,done,len⟩
  rw [← List.append_nil (wrapperEvents release u)]
  exact Path.piece .main run (.nil _)

#print axioms checked_frame
#print axioms Entry.saved
#print axioms Entry.capture_grants
#print axioms Entry.begin_path
#print axioms Entry.release_grants
#print axioms Exit.finish

end Crypto.BlsMillerDouble.X86_64
