import Proofs.Ed25519PublicKey.X86CallerPointLoop
import Proofs.Ed25519PublicKey.X86WordCopy

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

private def pointCopyBytes (n : Nat) : Nat := if n = 0 then 0 else 9 * n - 2

private theorem pointCopy_instruction (i : Fin 16) :
    checkedFragment pointDecode pointMulImage (470 + pointCopyBytes i.val) (stackCopyWord 0 i.val) = true := by
  exact (show ∀ i : Fin 16, checkedFragment pointDecode pointMulImage
    (470 + pointCopyBytes i.val) (stackCopyWord 0 i.val) = true from by decide +kernel) i

private theorem pointCopyCursor (s : Cpu) (i : Fin 16) (live : s.ms = none) :
    (run (stackCopyWord 0 i.val) s).rip = s.rip + BitVec.ofNat 64 (pointCopyBytes (i.val + 1) - pointCopyBytes i.val) := by
  let a := step (stackCopyRead (0 + 8 * i.val)) s
  have read := stackCopyRead_effect s (0 + 8 * i.val) live
  have active : a.ms = none := (congrArg Cpu.ms read).trans live
  have store := stackCopyWrite_effect a (8 * i.val) active
  change (step (stackCopyWrite (8 * i.val)) a).rip = _
  rw [store, show a.rip = _ from congrArg Cpu.rip read, BitVec.add_assoc, ← BitVec.ofNat_add]
  have size := (show ∀ i : Fin 16, (stackCopyRead (0 + 8 * i.val)).len + (stackCopyWrite (8 * i.val)).len =
    pointCopyBytes (i.val + 1) - pointCopyBytes i.val by decide +kernel) i
  simp only [size]

theorem stackCopyWord_granted (s : Cpu) (auth : Authority) (start i total : Nat) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp + BitVec.ofNat 64 start) total)
    (write : FieldWriteBytes auth (s.regs.get .rbx) total) (fit : 8 * i + 8 ≤ total) :
    observedDataGrants auth (stackCopyWord start i) s := by
  let a := step (stackCopyRead (start + 8 * i)) s
  have effect := stackCopyRead_effect s (start + 8 * i) live
  have rb : a.regs.get .rbx = s.regs.get .rbx := by
    rw [show a = _ from effect, Regs.get_set_ne _ _ _ _ (by decide)]
  have seenRead : Crypto.BlsFpNeg.X86_64.localAccesses s (stackCopyRead (start + 8 * i)) =
      some [⟨false, s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i), 8⟩] := by
    simp [stackCopyRead, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  have seenStore : Crypto.BlsFpNeg.X86_64.localAccesses a (stackCopyWrite (8 * i)) =
      some [⟨true, a.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [stackCopyWrite, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  change observedDataGrants auth [stackCopyRead (start + 8 * i), stackCopyWrite (8 * i)] s
  refine ⟨⟨[⟨false, s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i), 8⟩], seenRead, ?_⟩,
    ⟨[⟨true, a.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩], seenStore, ?_⟩, trivial⟩
  · intro event member p contains
    rw [List.mem_singleton] at member
    subst event
    obtain ⟨j, bound, atByte⟩ := contains
    change j < 8 at bound
    subst p
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i) + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i) + BitVec.ofNat 64 j)
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using read (8 * i + j) (by omega)
  · intro event member p contains
    rw [List.mem_singleton] at member
    subst event
    obtain ⟨j, bound, atByte⟩ := contains
    change j < 8 at bound
    subst p
    change canonical (a.regs.get .rbx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧
      auth.writable (a.regs.get .rbx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [rb, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write (8 * i + j) (by omega)

private theorem pointCopy_granted (s : Cpu) (auth : Authority) (i : Fin 16) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp) 128) (write : FieldWriteBytes auth (s.regs.get .rbx) 128) :
    observedDataGrants auth (stackCopyWord 0 i.val) s :=
  stackCopyWord_granted s auth 0 i.val 128 live (by simpa only [BitVec.add_zero] using read) write
    (by have := i.isLt; omega)

private def pointCopyPrefixCode (n : Nat) : List Instr :=
  (List.range n).flatMap (stackCopyWord 0)

theorem stackCopyAccess_append {decoder image base auth s first second}
    (a : MachineSeedAccess decoder image base auth s first)
    (b : MachineSeedAccess decoder image base auth (run first s) second) :
    MachineSeedAccess decoder image base auth s (first ++ second) := by
  induction a with
  | nil s => exact b
  | @next s i rest head tail ih => exact .next head (ih b)

private structure PointCopyPrefixRun (base : Val) (auth : Authority) (s : Cpu) (n : Nat) : Prop where
  bytes : loaded pointMulImage base (stackCopyPrefix s 0 n)
  path : PointMulPath base auth s (stackCopyPrefix s 0 n)
  placement : PointMulAccess base auth s (pointCopyPrefixCode n)
  pc : (stackCopyPrefix s 0 n).rip = base + BitVec.ofNat 64 (470 + pointCopyBytes n)
  live : (stackCopyPrefix s 0 n).ms = none
  rsp : (stackCopyPrefix s 0 n).regs.get .rsp = s.regs.get .rsp
  output : (stackCopyPrefix s 0 n).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem pointCopyPrefix_run {base auth s} (text : loaded pointMulImage base s)
    (code : CodeAuthority pointMulImage base auth) (pc : s.rip = base + 470#64) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp) 128) (write : FieldWriteBytes auth (s.regs.get .rbx) 128)
    (n : Nat) (bound : n ≤ 16) :
    PointCopyPrefixRun base auth s n := by
  induction n with
  | zero => exact ⟨text, .fragment ⟨[], [], .nil _⟩, .nil _, pc, live, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 16 := ⟨n, by omega⟩
    let mid := stackCopyPrefix s 0 n
    have old := ih (by omega)
    have control := stackCopyWord_effect mid 0 n old.live
    have grant := pointCopy_granted mid auth i old.live (old.rsp.symm ▸ read) (old.output.symm ▸ write)
    have place := fragmentPlacement_fromText (pointCopy_instruction i) old.pc old.bytes code grant control.live
    have nextPC : (stackCopyPrefix s 0 (n + 1)).rip = base + BitVec.ofNat 64 (470 + pointCopyBytes (n + 1)) := by
      change (run (stackCopyWord 0 n) mid).rip = _
      rw [pointCopyCursor mid i old.live, show mid.rip = _ from old.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ordered : pointCopyBytes n ≤ pointCopyBytes (n + 1) := by
        unfold pointCopyBytes
        split <;> split <;> omega
      have simplify : 470 + pointCopyBytes n + (pointCopyBytes (n + 1) - pointCopyBytes n) =
          470 + pointCopyBytes (n + 1) := by omega
      rw [show i.val = n from rfl, simplify]
    have before : run (pointCopyPrefixCode n) s = mid := (stackCopyPrefix_code s 0 n).symm
    have all : PointMulAccess base auth s (pointCopyPrefixCode (n + 1)) := by
      simp only [pointCopyPrefixCode, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact stackCopyAccess_append old.placement (before.symm ▸ place)
    exact ⟨fragment_keepsText place code old.bytes, old.path.trans (.fragment (MachineSeedPath.fragment place)),
      all, nextPC, control.live, control.stack.trans old.rsp, control.output.trans old.output⟩

structure PointCopyRun (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded pointMulImage base (run mulOutputCode s)
  path : PointMulPath base auth s (run mulOutputCode s)
  placement : PointMulAccess base auth s mulOutputCode
  rip : (run mulOutputCode s).rip = base + 612#64
  live : (run mulOutputCode s).ms = none
  rsp : (run mulOutputCode s).regs.get .rsp = s.regs.get .rsp

theorem callerPointOutput_fromMemory {base auth s} (text : loaded pointMulImage base s)
    (code : CodeAuthority pointMulImage base auth) (pc : s.rip = base + 470#64) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp) 128) (write : FieldWriteBytes auth (s.regs.get .rbx) 128) :
    PointCopyRun base auth s := by
  have body := pointCopyPrefix_run text code pc live read write 16 (by decide)
  have codeEq := pointCopy_code s
  have together : mulOutputCode = pointCopyPrefixCode 16 := by decide +kernel
  exact ⟨codeEq.symm ▸ body.bytes, codeEq.symm ▸ body.path, together.symm ▸ body.placement,
    codeEq.symm ▸ body.pc, codeEq.symm ▸ body.live, codeEq.symm ▸ body.rsp⟩


open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run)

structure PointMulReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded pointMulImage base s
  code : CodeAuthority pointMulImage base auth
  pc : s.rip = base + 612#64
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 392#64 + 48#64)) = true
  stack : FieldReadBytes auth (s.regs.get .rsp + 392#64) 56

set_option maxRecDepth 8192 in
theorem callerPointMulReturn_fromMemory {base auth s} (input : PointMulReturnMemory base auth s) :
    PointMulAccess base auth s mulRestore := by
  have grants : observedDataGrants auth mulRestore s := by
    change observedDataGrants auth (returnCode 392#64 7) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 392#64 7 input.live]
    apply popAccesses (s := releaseFrame s 392#64 7) returnSlots input.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 392#64 7).regs.get .rsp = s.regs.get .rsp + 392#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact input.stack j fit
  have done : (run mulRestore s).ms = none :=
    (congrArg Cpu.ms (return_run s 392#64 7 input.live input.link)).trans
      ((Crypto.HMACSHA256.X86_64.restored_live s 392#64 7).trans input.live)
  exact fragmentPlacement_fromText (off := 612) (by decide +kernel)
    input.pc input.text input.code grants done

end Crypto.Ed25519.PublicKey.X86_64
