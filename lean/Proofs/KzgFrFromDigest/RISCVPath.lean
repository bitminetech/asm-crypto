import Proofs.KzgFrFromDigest.RISCVReturn

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write allPerm_true_iff read8_of_cell)
open Crypto.Poly1305.RISCV64 (Op Replay DataGrants execute loaded CodeGrants checkFragment fragment_replay dataGrants_append)
open Crypto.X25519.Add.RISCV64 (execute_append scalar)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants SerialResult call_grants)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Keccak256 (byteLength)

def transfer : List Op := beforeCall ++ [call]

private theorem transfer_checked : checkFragment riscvInstructions 0 transfer = true := by decide +kernel

theorem transfer_effect {base : Addr} (c : Invocation base) : execute transfer c.cpu = called c.cpu := by
  rw [transfer, execute_append, entry_effect]
  rfl

private theorem transfer_grants {base : Addr} (c : Invocation base) : DataGrants transfer c.cpu := by
  rw [transfer, dataGrants_append]
  have branch (s : CPU) : DataGrants [call] s := ⟨rfl, trivial⟩
  exact ⟨c.prefix_grants, branch _⟩

attribute [local irreducible] called multiplied finished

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
theorem Prepared.stack_base {s : CPU} {base : Addr} (r : Prepared s base) :
    Crypto.Kzg.FrMul.RISCV64.savedStack (called s) = (stackRegion s).base := by
  change (called s).reg 2#5 - 80#64 = (stackRegion s).base
  rw [r.sp, frameBase, BitVec.sub_sub]
  rfl

private theorem call_rights {base : Addr} (c : Invocation base) : CallGrants (called c.cpu) := by
  let prep := prepared c
  have localRead p (inside : (localRegion c.cpu).Contains p) := c.readStack p (c.local_region.2 p inside)
  have childRead p (inside : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p) :=
    c.readStack p (c.nested_region.2 p inside)
  have childWrite p (inside : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p) :=
    c.writeStack p (c.nested_region.2 p inside)
  have first {a : Access} (allowed : a.permitted c.cpu.mem = true) : a.permitted (called c.cpu).mem = true :=
    (congrArg (fun s => a.permitted s.mem) (transfer_effect c)) ▸ permitted_after transfer c.cpu a allowed
  have aligned : (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).base.toNat % 8 = 0 := by
    change (Crypto.Kzg.FrMul.RISCV64.savedStack (called c.cpu)).toNat % 8 = 0
    rw [prep.stack_base]
    change (c.cpu.reg 2#5 - 224#64).toNat % 8 = 0
    rw [stack_sub 224 c.stackRoom]
    have original := c.stackAlign
    have room := c.stackRoom
    omega
  have left : (called c.cpu).reg 11 = (localRegion c.cpu).base := prep.left
  have right : (called c.cpu).reg 12 = (radixRegion base).base := prep.right
  have out : (called c.cpu).reg 10 = (outputRegion c.cpu).base := prep.output
  have pool : Crypto.Kzg.FrMul.RISCV64.poolAddress (called c.cpu) = (constantRegion base).base := by
    unfold Crypto.Kzg.FrMul.RISCV64.poolAddress
    rw [prep.pc]
    rfl
  constructor
  · intro off multiple fits
    rw [left]
    exact first (read_window _ _ c.local_region.1 (framing_aligned c) localRead off multiple
      (by change _ ≤ 144; omega))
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
    exact first (read_window _ _ c.nested_region.1 aligned childRead off multiple (by change _ ≤ 80; omega))
  · intro off multiple fits
    exact first (write_window _ _ c.nested_region.1 aligned childWrite off multiple (by change _ ≤ 80; omega))

private theorem callee_grants {base : Addr} (c : Invocation base) :
    DataGrants Crypto.Kzg.FrMul.RISCV64.program (called c.cpu) := call_grants _ (call_rights c)

private theorem tail_grants {base : Addr} (c : Invocation base) (w : Words)
    (h : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    DataGrants afterCall (multiplied c.cpu) := by
  have sp : (multiplied c.cpu).reg 2#5 = frameBase c.cpu := h.stack.trans (prepared c).sp
  have windows : SizedWindows 144 [2#5] [] (multiplied c.cpu) := by
    constructor
    · intro r member off aligned fits
      have same : r = 2#5 := by simpa using member
      subst r
      rw [sp]
      have access := read_window c.cpu (localRegion c.cpu) c.local_region.1 (framing_aligned c)
        (fun p hp => c.readStack p (c.local_region.2 p hp)) off aligned fits
      have atCall : (Access.read (frameBase c.cpu + BitVec.ofNat 64 off) .double).permitted (called c.cpu).mem = true :=
        (congrArg (fun s => (Access.read (frameBase c.cpu + BitVec.ofNat 64 off) .double).permitted s.mem)
          (transfer_effect c)) ▸ permitted_after transfer c.cpu _ access
      unfold multiplied
      exact permitted_after Crypto.Kzg.FrMul.RISCV64.program (called c.cpu) _ atCall
    · simp
  have split : afterCall = restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 144) 2, scalar .ret 2] := rfl
  rw [split, dataGrants_append]
  exact ⟨phase_grants windows (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

private theorem keep_image {bytes other : List (Array UInt8)} {base atOther : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t)
    (declared : loaded other atOther s) (granted : CodeGrants other atOther s) :
    loaded other atOther t ∧ CodeGrants other atOther t := by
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
  wrapper : Replay riscvInstructions base c.cpu transfer early (called c.cpu)
  inner : Replay Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) (called c.cpu)
    Crypto.Kzg.FrMul.RISCV64.program body (multiplied c.cpu)
  tail : Replay riscvInstructions base (multiplied c.cpu) afterCall suffix (finished c.cpu)

set_option maxRecDepth 16000 in
theorem native_path {base : Addr} (c : Invocation base) (w : Words)
    (h : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    ∃ early body suffix, Path c early body suffix := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨early, pre⟩ := fragment_replay transfer_checked pc (c.image .canonical)
    (c.code_grant .canonical) (transfer_grants c)
  rw [transfer_effect c] at pre
  have pcMul : (called c.cpu).pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using (prepared c).pc
  obtain ⟨callee, calleeCode⟩ := keep_image pre (c.image .multiply) (c.code_grant .multiply)
  obtain ⟨body, ran⟩ := fragment_replay Crypto.Kzg.FrMul.RISCV64.image_checked pcMul callee calleeCode (callee_grants c)
  have inner : Replay Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) (called c.cpu)
      Crypto.Kzg.FrMul.RISCV64.program body (multiplied c.cpu) := by
    unfold multiplied
    exact ran
  obtain ⟨preWrapper, preCode⟩ := keep_image pre (c.image .canonical) (c.code_grant .canonical)
  obtain ⟨image, code⟩ := keep_image inner preWrapper preCode
  obtain ⟨suffix, after⟩ := fragment_replay suffix_checked (c.mul_pc w h) image code (tail_grants c w h)
  refine ⟨early, body, suffix, pre, inner, ?_⟩
  unfold finished
  exact after

end Crypto.Kzg.FrFromDigest.RISCV64
