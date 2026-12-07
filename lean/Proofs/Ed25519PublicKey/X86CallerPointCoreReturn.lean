import Proofs.Ed25519PublicKey.X86CallerPointFieldSequence
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

structure PointCoreReturnMemory (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded (pointImage op) base s
  code : CodeAuthority (pointImage op) base auth
  pc : s.rip = base + BitVec.ofNat 64 (pointCoreReturnPC op)
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + pointOwnFrame op + 48#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + pointOwnFrame op + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + pointOwnFrame op + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem callerPointCoreReturn {op base auth s} (entry : PointCoreReturnMemory op base auth s) :
    PointAccess op base auth s (pointReturnCode op) := by
  let frame := pointOwnFrame op
  have grants : observedDataGrants auth (pointReturnCode op) s := by
    change observedDataGrants auth (returnCode frame 7) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s frame 7 entry.live]
    apply popAccesses (s := releaseFrame s frame 7) returnSlots entry.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h;
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s frame 7).regs.get .rsp = s.regs.get .rsp + frame := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact entry.stack j fit
  have done : (run (pointReturnCode op) s).ms = none :=
    (congrArg Cpu.ms (return_run s frame 7 entry.live entry.link)).trans
      ((Crypto.HMACSHA256.X86_64.restored_live s frame 7).trans entry.live)
  exact fragmentPlacement_fromText (off := pointCoreReturnPC op) (by cases op <;> decide +kernel)
    entry.pc entry.text entry.code grants done

end Crypto.Ed25519.PublicKey.X86_64
