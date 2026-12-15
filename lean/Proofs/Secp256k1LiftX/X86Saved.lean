import Proofs.Secp256k1LiftX.X86Engine
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 210000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside pushedMemory)

theorem saved_base (s : Cpu) : (savedArea s).base = s.regs.get .rsp - 48#64 := by
  change s.regs.get .rsp - 464#64 + 416#64 = _
  bv_omega

theorem local_base (s : Cpu) : (localsArea s).base = s.regs.get .rsp - 248#64 := by
  change s.regs.get .rsp - 464#64 + 216#64 = _
  bv_omega

theorem Invocation.saved_valid {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) : (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.extent (by exact Nat.le_refl 464)

structure Saved (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = (localsArea s).base
  input : u.regs.get .rdi = (inputBuffer s).base
  output : u.regs.get .rsi = (outputBuffer s).base
  pc : u.rip = s.rip + 17#64
  outside : ∀ p, ¬(savedArea s).Contains p → (byteView u.mem).cells p = (byteView s.mem).cells p
  live : u.ms = none
  memory : u.mem = pushedMemory s 6

theorem Invocation.saved {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Saved s (opened s) := by
  unfold opened enter
  rw [caller_enter_execution _ _ _ c.live]
  obtain ⟨live,pc,regs,memory⟩ := entered_caller_state s 200#64 7
  refine ⟨?_,?_,?_,pc,?_,live.trans c.live,memory⟩
  · rw [regs,Regs.get_set_same,local_base,callerStack,BitVec.sub_sub]; rfl
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]; rfl
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]; rfl
  · intro p outside
    have delta := caller_outside_delta _ c.saved_valid p outside
    rw [saved_base] at delta
    rw [memory]
    have equal := frame_saved_outside .entry s p delta
    rw [frame_saved_memory] at equal
    simp only [byteView,Arm64.Memory.ofFn,equal]

theorem Invocation.saved_frame {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (storage base s).Frame (byteView (opened s).mem) (byteView s.mem) (byteView (opened s).mem) :=
  ⟨fun p h _ => c.saved.outside p (mt (c.storage_valid.saved p) h),fun _ _ => rfl⟩

end Crypto.Secp256k1.LiftX.X86_64
