import Proofs.BlsFpFromBytes.RISCVStandardGrants
import Proofs.BlsFpMul.RISCVStandardSail
import Proofs.BlsFpMul.RISCVStandardGrants
import Proofs.BlsFpFromBytes.RISCVStandardMul

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write allPerm_true_iff read8_of_cell)
open Crypto.Poly1305.RISCV64 (Op Replay DataGrants execute loaded CodeGrants checkFragment fragment_replay dataGrants_append)
open Crypto.X25519.Add.RISCV64 (execute_append scalar)
open Crypto.BlsFpNeg (Words)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.BlsFpMul.RISCV64.StandardCall (CallGrants SerialResult call_grants)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpCanonical.RISCV64 (frameBase permitted_after)


def transfer : List Op := (beforeTest ++ [test]) ++ (validSetup ++ [call])

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
theorem transfer_effect (s : CPU) : execute transfer s = called s := by
  rw [transfer, execute_append, decided_effect, execute_append, setup_effect]
  rfl

def finished (s : CPU) := execute (tail 0) (multiplied s)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
theorem call_from_decision (s : CPU) : execute (validSetup ++ [call]) (decided s) = called s := by
  rw [execute_append, setup_effect]
  rfl

attribute [local irreducible] called

private theorem aligned_addr (p : Addr) (off : Nat) (pa : p.toNat % 8 = 0) (oa : off % 8 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem read_window (s : CPU) (r : Region) (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (allow : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned multiple, caller_region_read _ _ valid allow _ _ fits⟩

private theorem write_window (s : CPU) (r : Region) (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (allow : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned multiple, caller_region_write _ _ valid allow _ _ fits⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem CallReady.stack_base {base : Addr} {c : Invocation base} (r : CallReady c) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (called c.cpu) = (stackRegion c.cpu).base := by
  change (called c.cpu).reg 2#5 - 80#64 = (stackRegion c.cpu).base
  rw [r.sp, frameBase, BitVec.sub_sub]
  rfl

private theorem call_rights {base : Addr} (c : Invocation base) (prep : CallReady c) : CallGrants (called c.cpu) := by
  have localRead p (inside : (localRegion c.cpu).Contains p) := c.readStack p (c.local_region.2 p inside)
  have childRead p (inside : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p) :=
    c.readStack p ((c.nested_region prep).2 p inside)
  have childWrite p (inside : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p) :=
    c.writeStack p ((c.nested_region prep).2 p inside)
  have first {a : Access} (allowed : a.permitted c.cpu.mem = true) : a.permitted (called c.cpu).mem = true :=
    (congrArg (fun s => a.permitted s.mem) (transfer_effect c.cpu)) ▸ permitted_after transfer c.cpu a allowed
  have aligned : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).base.toNat % 8 = 0 := by
    change (Crypto.Kzg.FrMul.RISCV64.savedStack (called c.cpu)).toNat % 8 = 0
    rw [prep.stack_base]
    change (c.cpu.reg 2#5 - 240#64).toNat % 8 = 0
    rw [stack_sub 240 c.stackRoom]
    have original := c.stackAlign
    have room := c.stackRoom
    omega
  have left : (called c.cpu).reg 10 = (localRegion c.cpu).base := prep.left
  have right : (called c.cpu).reg 11 = (radixRegion base).base := prep.right
  have out : (called c.cpu).reg 12 = (outputRegion c.cpu).base := prep.dst
  have pool : Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress (called c.cpu) = (constantRegion base).base := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
    rw [prep.pc]
    rfl
  constructor
  · intro off multiple fits
    rw [left]
    exact first (read_window _ _ c.local_region.1 (framing_aligned c) localRead off multiple
      (by change _ ≤ 160; omega))
  · intro off multiple fits
    rw [right]
    exact first (read_window _ _ c.radixValid c.radixAlign c.readRadix off multiple fits)
  · intro off multiple fits
    rw [pool]
    exact first (read_window _ _ c.constantValid c.constantAlign c.readConstants off multiple fits)
  · intro off multiple fits
    rw [out]
    exact first (write_window _ _ c.outputValid c.outputAlign c.writeOutput off multiple fits)
  · intro off multiple fits
    exact first (read_window _ _ (c.nested_region prep).1 aligned childRead off multiple (by change _ ≤ 80; omega))
  · intro off multiple fits
    exact first (write_window _ _ (c.nested_region prep).1 aligned childWrite off multiple (by change _ ≤ 80; omega))

private theorem callee_grants {base : Addr} (c : Invocation base) (ready : CallReady c) :
    DataGrants Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (called c.cpu) := call_grants _ (call_rights c ready)

private theorem keep_image {bytes other : List (Array UInt8)} {base atOther : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t)
    (declared : Crypto.Poly1305.RISCV64.loaded other atOther s) (granted : CodeGrants other atOther s) :
    Crypto.Poly1305.RISCV64.loaded other atOther t ∧ CodeGrants other atOther t := by
  induction path with
  | nil => exact ⟨declared, granted⟩
  | @step s t op rest trace fetched safe run ih =>
    apply ih _ (granted.keep op)
    intro byte present
    have executable := (allPerm_true_iff _ _ _ _).mp granted.executable byte present
    have same := op.protected_cell s (atOther + BitVec.ofNat 64 byte) safe (by simp [executable])
    change UInt8.ofBitVec ((op.step s).mem.read8 (atOther + BitVec.ofNat 64 byte)) = _
    rw [read8_of_cell _ same]
    exact declared byte present

structure Path {base : Addr} (c : Invocation base) (early body suffix : List (List Access)) : Prop where
  wrapper : Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base c.cpu transfer early (called c.cpu)
  inner : Replay Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase base) (called c.cpu)
    Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode body (multiplied c.cpu)
  tail : Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base (multiplied c.cpu) (tail 0) suffix (finished c.cpu)


set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem accept_replay {base : Addr} (c : Invocation base) (valid : c.valid) (ready : CallReady c) (w : Words)
    (result : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    ∃ early body suffix, Path c early body suffix := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨before, first⟩ := fragment_replay decision_checked entry (c.image .parser)
    (c.code_grant .parser) (decision_grants c)
  rw [decided_effect] at first
  obtain ⟨still, exec⟩ := first.keeps_code (c.image .parser) (c.code_grant .parser)
  have accept : (decided c.cpu).pc = base + BitVec.ofNat 64 608 := by rw [decision_pc, if_pos valid]
  have data : DataGrants (validSetup ++ [call]) (decided c.cpu) := by
    rw [dataGrants_append]
    exact ⟨setup_grants c, ⟨rfl, trivial⟩⟩
  obtain ⟨setup, args⟩ := fragment_replay call_checked accept still exec data
  rw [call_from_decision] at args
  have pre : Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base c.cpu transfer (before ++ setup) (called c.cpu) :=
    first.append args
  have pcMul : (called c.cpu).pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using ready.pc
  obtain ⟨callee, calleeCode⟩ := keep_image pre (c.image .multiply) (c.code_grant .multiply)
  obtain ⟨body, ran⟩ := fragment_replay Crypto.BlsFpMul.RISCV64.StandardCall.image_checked pcMul callee calleeCode (callee_grants c ready)
  have inner : Replay Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase base) (called c.cpu)
      Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode body (multiplied c.cpu) := ran
  obtain ⟨preWrapper, preCode⟩ := pre.keeps_code (c.image .parser) (c.code_grant .parser)
  obtain ⟨image, exec⟩ := keep_image inner preWrapper preCode
  have continued : (multiplied c.cpu).pc = base + BitVec.ofNat 64 632 := ready.mul_pc w result
  have permissions (access : Access) (allowed : access.permitted c.cpu.mem = true) :
      access.permitted (multiplied c.cpu).mem = true := by
    have initial : access.permitted (called c.cpu).mem = true := by
      rw [← transfer_effect]
      exact permitted_after _ _ _ allowed
    unfold multiplied
    exact permitted_after _ _ _ initial
  obtain ⟨suffix, after⟩ := fragment_replay accept_checked continued image exec
    (tail_grants c _ 0 (result.stack.trans ready.sp) permissions)
  exact ⟨before ++ setup, body, suffix, pre, inner, after⟩

end Crypto.BlsFpFromBytes.StandardRISCV64
