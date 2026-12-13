import Proofs.ChaCha20.RISCV64BlockGrants
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.RISCV64.RegisterFrame

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access Instruction)
open Crypto.HMACSHA256.RISCV64 (local_permissions local_perm local_protected)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

def Op.destination : Op → Option Reg
  | .core (.scalar i) => i.op.destination
  | .core (.sub r ..) | .core (.lui r ..) | .core (.jal r ..) | .addImmediateWord r .. => some r

theorem Op.keeps_register (op : Op) (s : CPU) (r : Reg) (untouched : op.destination ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core op =>
    cases op with
    | scalar i => exact i.reg_unchanged s r untouched
    | sub d a b | lui d a =>
      have distinct : r ≠ d := fun e => untouched (by rw [e]; rfl)
      by_cases zero : r = 0#5
      · subst r; rfl
      · simp [Op.step, Crypto.HMACSHA256.RISCV64.Op.step, distinct, zero]
    | jal d a =>
      have distinct : r ≠ d := fun e => untouched (by rw [e]; rfl)
      change (s.put d (s.pc + 4#64)).reg r = s.reg r
      by_cases zero : r = 0#5
      · subst r; rfl
      · simp [distinct, zero]
  | addImmediateWord dst src imm width =>
    have distinct : r ≠ dst := fun e => untouched (by rw [e]; rfl)
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [Op.step, distinct, zero]

theorem Op.perm (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op
  · exact local_perm s _ p
  · rfl

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) (n : Nat) :
    (op.step s).mem.canWrite p n = s.mem.canWrite p n ∧
      (s.mem.canRead p n = true → (op.step s).mem.canRead p n = true) := by
  cases op
  · exact local_permissions s _ p n
  · exact ⟨rfl, id⟩

theorem Op.protected (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op
  · exact local_protected s _ p allowed unwritable
  · rfl

inductive BlockReplay (base : Addr) : CPU → List Op → List (List Access) → CPU → Prop where
  | nil (s : CPU) : BlockReplay base s [] [] s
  | step {s out : CPU} {i : Op} {tail : List Op} {events : List (List Access)}
      (fetched : fetch base s = some i)
      (allowed : (i.accesses s).all (Access.permitted s.mem) = true)
      (later : BlockReplay base (i.step s) tail events out) :
    BlockReplay base s (i :: tail) (i.accesses s :: events) out

theorem BlockReplay.append {base : Addr} {s t out : CPU} {a b : List Op} {x y : List (List Access)}
    (first : BlockReplay base s a x t) (rest : BlockReplay base t b y out) :
    BlockReplay base s (a ++ b) (x ++ y) out := by
  induction first with
  | nil => exact rest
  | step fetch permit _ ih => exact .step fetch permit (ih rest)

private theorem AddressPath.split {base : Addr} {s out : CPU} {a b : List Op}
    (path : AddressPath base s (a ++ b) out) :
    AddressPath base s a (execute a s) ∧ AddressPath base (execute a s) b out := by
  induction a generalizing s with
  | nil => exact ⟨.nil s, path⟩
  | cons i tail ih =>
    cases path with
    | step pc bound parsed rest =>
      obtain ⟨head, last⟩ := ih rest
      exact ⟨.step pc bound parsed head, last⟩

def reserveBlock : Op := .core (.scalar ⟨.addi 2#5 2#5 (-96#64), 2⟩)
def releaseBlock : Op := .core (.scalar ⟨.addi 2#5 2#5 96#64, 2⟩)
def returnBlock : Op := .core (.scalar ⟨.ret, 2⟩)

private def statusBlock : Op := .core (.scalar ⟨.addi keyReg 0#5 0#64, 2⟩)

private def middleBlock : List Op :=
  saveCode.drop 1 ++ loadCode ++ loopPath 10 ++ feedCode ++ restoreCode.take 12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 26000000 in
private theorem block_pieces : blockPath = [reserveBlock] ++ middleBlock ++ [statusBlock, releaseBlock, returnBlock] := by
  decide +kernel

private def keepsBases (i : Op) : Bool :=
  !([2#5, keyReg, counterReg, nonceReg, outputReg] : List Reg).any (fun r => i.destination == some r)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem middle_keeps : middleBlock.all keepsBases = true := by decide +kernel

private theorem preserves_base_register {s : CPU} {op : Op}
    (unchanged : keepsBases op = true) {r : Reg}
    (inList : r ∈ ([2#5, keyReg, counterReg, nonceReg, outputReg] : List Reg)) :
    (op.step s).reg r = s.reg r := by
  apply op.keeps_register s
  intro changes
  have found : ([2#5, keyReg, counterReg, nonceReg, outputReg] : List Reg).any (fun r => op.destination == some r) = true :=
    List.any_eq_true.mpr ⟨r, inList, by simp [changes]⟩
  simp [keepsBases, found] at unchanged

private theorem step_grants {base : Addr} {s : CPU} {op : Op} (entry : BlockGrants base s)
    (unchanged : keepsBases op = true) : BlockGrants base (op.step s) := by
  have preserved (r : Reg) (inList : r ∈ ([2#5, keyReg, counterReg, nonceReg, outputReg] : List Reg)) :=
    preserves_base_register (s := s) unchanged inList
  have sp := preserved 2#5 (by simp)
  have keyPtr : key (op.step s) = key s := preserved keyReg (by simp)
  have counterPtr : (op.step s).reg counterReg = s.reg counterReg := preserved counterReg (by simp)
  have noncePtr : nonce (op.step s) = nonce s := preserved nonceReg (by simp)
  have destPtr : destination (op.step s) = destination s := preserved outputReg (by simp)
  have exec := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.perm s) (·.x) base blockSize
  refine ⟨entry.baseAligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Arm64.Memory.canExec, exec] using entry.executable
  · rw [keyPtr]; exact entry.keyAligned
  · rw [counterPtr]; exact entry.counterAligned
  · rw [noncePtr]; exact entry.nonceAligned
  · rw [destPtr]; exact entry.targetAligned
  · rw [sp]; exact entry.stackAligned
  · rw [keyPtr]; exact (op.permissions s _ _).2 entry.keyReadable
  · rw [counterPtr]; exact (op.permissions s _ _).2 entry.counterReadable
  · rw [noncePtr]; exact (op.permissions s _ _).2 entry.nonceReadable
  · rw [destPtr, (op.permissions s _ _).1]; exact entry.targetWritable
  · rw [sp]; exact (op.permissions s _ _).2 entry.stackReadable
  · rw [sp, (op.permissions s _ _).1]; exact entry.stackWritable

private theorem image_size : Crypto.Keccak256.byteLength blockInstructions = blockSize := by decide +kernel

private theorem loaded_next {base : Addr} {s : CPU} (op : Op) (code : loaded base s)
    (executable : s.mem.canExec base blockSize = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : loaded base (op.step s) := by
  intro j hj
  have inside : j < blockSize := by simpa only [image_size] using hj
  have exec := (allPerm_true_iff _ _ _ _).mp executable _ inside
  have same := op.protected s (base + BitVec.ofNat 64 j) allowed (by simp [exec])
  have byte := read8_of_cell _ same
  exact (congrArg UInt8.ofBitVec byte).trans (code _ hj)

private theorem retire_middle {base : Addr} {s out : CPU} {code : List Op}
    (path : AddressPath base s code out) (image : loaded base s)
    (allowed : code.all keepsBases = true) (entry : BlockGrants base s) :
    ∃ events, BlockReplay base s code events out ∧ loaded base out ∧ BlockGrants base out := by
  induction path with
  | nil _ => exact ⟨[], .nil _, image, entry⟩
  | @step s t off op tail pc bound parsed _ ih =>
    have grants := block_step_granted entry pc parsed
    have fetch := fetch_loaded image pc bound parsed
    obtain ⟨later, rest, final, finalGrants⟩ := ih (loaded_next op image entry.executable grants)
      (Bool.and_eq_true_iff.mp allowed).2 (step_grants entry (Bool.and_eq_true_iff.mp allowed).1)
    exact ⟨_, .step fetch grants rest, final, finalGrants⟩

private def fetchOnly : Op → Bool
  | .core (.scalar ⟨.load .., _⟩) | .core (.scalar ⟨.store .., _⟩) => false
  | _ => true

private theorem just_fetch (s : CPU) (op : Op) (only : fetchOnly op = true) :
    op.accesses s = [.fetch s.pc op.width] := by
  cases op with
  | core op =>
    cases op with
    | scalar inst =>
      rcases inst with ⟨i, width⟩
      cases i <;> first | rfl | contradiction
    | lui | sub | jal => rfl
  | addImmediateWord => rfl

private theorem retire_control {base : Addr} {s out : CPU} {code : List Op}
    (path : AddressPath base s code out) (image : loaded base s) (aligned : base.toNat % 2 = 0)
    (executable : s.mem.canExec base blockSize = true) (noData : code.all fetchOnly = true) :
    ∃ events, BlockReplay base s code events out ∧ loaded base out := by
  induction path with
  | nil _ => exact ⟨[], .nil _, image⟩
  | @step s t off op tail pc bound decoded _ ih =>
    have decode := fetch_loaded image pc bound decoded
    have permission := block_fetch_site aligned executable pc decoded
    have allowed : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [just_fetch s op (Bool.and_eq_true_iff.mp noData).1]
      simp [permission]
    have execNext : (op.step s).mem.canExec base blockSize = true := by
      unfold Arm64.Memory.canExec at *
      rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.perm s)]
      exact executable
    obtain ⟨events, later, loadedOut⟩ := ih (loaded_next op image executable allowed) execNext
      (Bool.and_eq_true_iff.mp noData).2
    exact ⟨_, .step decode allowed later, loadedOut⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem block_replay {base : Addr} (s : CPU) (pc : s.pc = base) (image : loaded base s)
    (entry : BlockGrants base (reserveBlock.step s)) :
    ∃ events, BlockReplay base s blockPath events (runBlock s) := by
  have path := block_path s pc
  rw [block_pieces] at path ⊢
  obtain ⟨initial, rest⟩ := path.split (a := [reserveBlock])
  have firstExec : execute [reserveBlock] s = reserveBlock.step s := rfl
  rw [firstExec] at initial rest
  have code : s.mem.canExec base blockSize = true := entry.executable
  obtain ⟨_, head, loadedHead⟩ := retire_control initial image entry.baseAligned code (by decide +kernel)
  obtain ⟨body, finish⟩ := rest.split (a := middleBlock)
  obtain ⟨_, mid, loadedMid, grants⟩ := retire_middle body loadedHead middle_keeps entry
  obtain ⟨_, tail, _⟩ := retire_control finish loadedMid grants.baseAligned grants.executable (by decide +kernel)
  exact ⟨_, head.append (mid.append tail)⟩

private theorem op_accesses_with_memory (i : Op) (s : CPU) (m : Arm64.Memory) :
    i.accesses (s.write m) = i.accesses s := by
  cases i with
  | addImmediateWord => rfl
  | core i =>
    cases i with
    | sub | lui | jal => rfl
    | scalar i =>
      rcases i with ⟨op, width⟩
      cases op <;> rfl

private theorem frozen_grants {base : Addr} {s : CPU} {op : Op} {m : Arm64.Memory}
    (entry : BlockGrants base (s.write m)) (unchanged : keepsBases op = true) :
    BlockGrants base ((op.step s).write m) := by
  have sp := preserves_base_register (s := s) unchanged (r := 2#5) (by simp)
  have k := preserves_base_register (s := s) unchanged (r := keyReg) (by simp)
  have c := preserves_base_register (s := s) unchanged (r := counterReg) (by simp)
  have n := preserves_base_register (s := s) unchanged (r := nonceReg) (by simp)
  have d := preserves_base_register (s := s) unchanged (r := outputReg) (by simp)
  exact ⟨entry.baseAligned, entry.executable,
    by simpa only [key, Crypto.RISCV64.reg_write, k] using entry.keyAligned,
    by simpa only [Crypto.RISCV64.reg_write, c] using entry.counterAligned,
    by simpa only [nonce, Crypto.RISCV64.reg_write, n] using entry.nonceAligned,
    by simpa only [destination, Crypto.RISCV64.reg_write, d] using entry.targetAligned,
    by simpa only [Crypto.RISCV64.reg_write, sp] using entry.stackAligned,
    by simpa only [key, Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, k] using entry.keyReadable,
    by simpa only [Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, c] using entry.counterReadable,
    by simpa only [nonce, Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, n] using entry.nonceReadable,
    by simpa only [destination, Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, d] using entry.targetWritable,
    by simpa only [Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, sp] using entry.stackReadable,
    by simpa only [Crypto.RISCV64.reg_write, Crypto.RISCV64.memory_write, sp] using entry.stackWritable⟩

private theorem middle_data_granted {base : Addr} {s out : CPU} {code : List Op}
    (path : AddressPath base s code out) (m : Arm64.Memory) (known : code.all keepsBases = true)
    (entry : BlockGrants base (s.write m)) :
    ∀ a ∈ dataObservations code s, a.permitted m = true := by
  induction path with
  | nil => simp only [dataObservations, List.not_mem_nil, false_implies, implies_true]
  | @step s t off op tail pc fits decoded _ ih =>
    intro a whereAt
    rcases List.mem_append.mp whereAt with now | later
    · have permitted := block_step_granted entry (show (s.write m).pc = atByte base off from pc) decoded
      rw [op_accesses_with_memory op s m] at permitted
      exact List.all_eq_true.mp permitted a (List.mem_of_mem_drop now)
    · have h := Bool.and_eq_true_iff.mp known
      exact ih h.2 (frozen_grants entry h.1) a later

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem block_data_granted {base : Addr} {s : CPU} (pc : s.pc = base) (m : Arm64.Memory)
    (entry : BlockGrants base ((reserveBlock.step s).write m)) :
    ∀ a ∈ dataObservations blockPath s, a.permitted m = true := by
  have path := block_path s pc
  rw [block_pieces] at path ⊢
  obtain ⟨_, rest⟩ := path.split (a := [reserveBlock])
  have start : execute [reserveBlock] s = reserveBlock.step s := rfl
  rw [start] at rest
  obtain ⟨body, _⟩ := rest.split (a := middleBlock)
  have init : dataObservations [reserveBlock] s = [] := rfl
  have last (s : CPU) : dataObservations [statusBlock, releaseBlock, returnBlock] s = [] := rfl
  rw [List.append_assoc, data_observations_append [reserveBlock], data_observations_append middleBlock, init, start, last,
    List.nil_append, List.append_nil]
  exact middle_data_granted body m middle_keeps entry

end Crypto.ChaCha20.RISCV64
