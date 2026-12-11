import Proofs.Ed25519FePow.X86FreshCopy
import Proofs.Ed25519FePow.X86FreshFragments

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.X86_64 (Event)

theorem transfer_events (s : Cpu) (srcReg dstReg : GPR) (src dst : Val)
    (loadLen storeLen : Nat) (other : dstReg ≠ .rax) (live : s.ms = none) :
    publicEvents (transferWordFrom srcReg src dst dstReg loadLen storeLen) s =
      [(s.rip, ⟨.mov .q (.reg .rax) (.mem {base := some srcReg, disp := src}), loadLen⟩,
        [⟨false, s.regs.get srcReg + src, 8⟩]),
       (s.rip + BitVec.ofNat 64 loadLen,
        ⟨.mov .q (.mem {base := some dstReg, disp := dst}) (.reg .rax), storeLen⟩,
        [⟨true, s.regs.get dstReg + dst, 8⟩])] := by
  let read : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some srcReg, disp := src}), loadLen⟩
  have beforeStore : step read s =
      {s with
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get srcReg + src)),
        rip := s.rip + BitVec.ofNat 64 loadLen} := by
    dsimp only [read]
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [Value.writeView_q, Ea.addr, Ea.offset]
  simp [transferWordFrom, publicEvents, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    show X86.step read s = _ from beforeStore, read, Regs.get_set_ne, Ne.symm other]

structure SameTransferState (srcReg dstReg : GPR) (s t : Cpu) : Prop where
  leftLive : s.ms = none
  rightLive : t.ms = none
  pc : s.rip = t.rip
  srcAddress : s.regs.get srcReg = t.regs.get srcReg
  dstAddress : s.regs.get dstReg = t.regs.get dstReg

theorem transfer_paired {srcReg dstReg : GPR} {s t : Cpu} (same : SameTransferState srcReg dstReg s t)
    (src dst : Val) (loadLen storeLen : Nat) (srcOther : srcReg ≠ .rax) (dstOther : dstReg ≠ .rax) :
    let code := transferWordFrom srcReg src dst dstReg loadLen storeLen
    publicEvents code s = publicEvents code t ∧
      SameTransferState srcReg dstReg (execute code s) (execute code t) := by
  refine ⟨?_, ?_⟩
  · rw [transfer_events _ _ _ _ _ _ _ dstOther same.leftLive,
      transfer_events _ _ _ _ _ _ _ dstOther same.rightLive, same.pc, same.srcAddress, same.dstAddress]
  · rw [transferWordFrom_effect _ _ _ _ _ _ _ dstOther same.leftLive,
      transferWordFrom_effect _ _ _ _ _ _ _ dstOther same.rightLive]
    exact ⟨same.leftLive, same.rightLive, by rw [same.pc],
      by simpa only [Regs.get_set_ne _ _ _ _ (Ne.symm srcOther)] using same.srcAddress,
      by simpa only [Regs.get_set_ne _ _ _ _ (Ne.symm dstOther)] using same.dstAddress⟩

theorem transfers_paired {srcReg dstReg : GPR} {s t : Cpu}
    (same : SameTransferState srcReg dstReg s t) (indices : List Nat)
    (fromOffset toOffset loadSize storeSize : Nat → Nat)
    (srcOther : srcReg ≠ .rax) (dstOther : dstReg ≠ .rax) :
    let code := indices.flatMap fun i => transferWordFrom srcReg
      (BitVec.ofNat 64 (fromOffset i)) (BitVec.ofNat 64 (toOffset i)) dstReg (loadSize i) (storeSize i)
    publicEvents code s = publicEvents code t ∧
      SameTransferState srcReg dstReg (execute code s) (execute code t) := by
  induction indices generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons i tail ih =>
    obtain ⟨head, next⟩ := transfer_paired same (BitVec.ofNat 64 (fromOffset i))
      (BitVec.ofNat 64 (toOffset i)) (loadSize i) (storeSize i) srcOther dstOther
    obtain ⟨rest, done⟩ := ih next
    simp only [List.flatMap_cons, publicEvents_append]
    exact ⟨by rw [head, rest], by simpa only [execute, List.foldl_append] using done⟩

theorem square_copy_events_eq {s t : Cpu} (same : SameTransferState .rsp .rsp s t) :
    publicEvents powerSquareCopy s = publicEvents powerSquareCopy t :=
  (transfers_paired same (List.range 4) (fun i => 64 + 8*i) (fun i => 32 + 8*i)
    (fun _ => 5) (fun _ => 5) (by decide) (by decide)).1

theorem output_events_eq {s t : Cpu} (same : SameTransferState .rsp .rbx s t) :
    publicEvents powerOutputCode s = publicEvents powerOutputCode t :=
  (transfers_paired same (List.range 4) (fun i => 32 + 8*i) (fun i => 8*i)
    (fun _ => 5) (fun i => if i = 0 then 3 else 4) (by decide) (by decide)).1

end Crypto.Ed25519.FePow.X86_64
