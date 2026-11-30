import Proofs.ChaCha20.RISCV64XorPath

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Keccak256 (CodeLoaded fetchBytes decodedBytes)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell address_reconstruct)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

def loadedLinked (base : Addr) (s : CPU) : Prop :=
  loaded base s ∧ CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (atByte base xorOffset) xorInstructions

def fetchLinked (base : Addr) (s : CPU) : Option Op := do
  let expected ← linkedDecode (s.pc - base).toNat
  decodeChunk (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc expected.width)

private theorem xor_bytes : Crypto.Keccak256.byteLength xorInstructions = xorSize := by decide +kernel
private theorem block_bytes : Crypto.Keccak256.byteLength blockInstructions = blockSize := by decide +kernel

set_option maxRecDepth 8192 in
theorem fetch_linked_loaded {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (image : loadedLinked base s) (pc : s.pc = atByte base off) (fits : off < 2 ^ 64)
    (parsed : linkedDecode off = some op) : fetchLinked base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, atByte, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetchLinked
  change (linkedDecode (s.pc - base).toNat).bind _ = _
  rw [relative, parsed, Option.bind_some]
  cases block : decodeAt off with
  | some chosen =>
    have opcode : chosen = op := Option.some.inj (by simpa only [linkedDecode, block, Option.orElse_some] using parsed)
    subst chosen
    have loadedBlock := fetch_loaded image.1 pc fits block
    unfold fetch at loadedBlock
    simpa only [relative, block, Option.bind_some] using loadedBlock
  | none =>
    have atXor : xorOffset ≤ off := by
      by_contra! early
      simp [linkedDecode, block, if_neg (Nat.not_le_of_gt early)] at parsed
    have located : Crypto.Keccak256.instructionAt xorCode (off - xorOffset) = some op := by
      simpa [linkedDecode, block, atXor] using parsed
    unfold Crypto.Keccak256.instructionAt at located
    obtain ⟨sites, decoded, picked⟩ := Option.bind_eq_some_iff.mp located
    obtain ⟨entry, seek, namely⟩ := Option.bind_eq_some_iff.mp picked
    have actual : entry = (off - xorOffset, op) := Prod.ext (by simpa using List.find?_some seek) (Option.some.inj namely)
    have present := List.mem_of_find?_eq_some seek
    rw [actual] at present
    unfold xorCode at decoded
    obtain ⟨range⟩ := decodedBytes decoded present
    have addr : s.pc = atByte (atByte base xorOffset) (off - xorOffset) := by
      rw [pc, atByte_add, Nat.add_sub_of_le atXor]
    rw [addr]
    exact range.fetch_code image.2

private theorem exec_perm (op : Op) (s : CPU) (p : Addr) (n : Nat) :
    (op.step s).mem.canExec p n = s.mem.canExec p n := by
  simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.perm s)]

private theorem accesses_monotone (op : Op) (s : CPU) (a : Access)
    (granted : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases a with
  | read p width =>
    obtain ⟨aligned, read⟩ := Bool.and_eq_true_iff.mp granted
    exact Bool.and_eq_true_iff.mpr ⟨aligned, (op.permissions s p width.bytes).2 read⟩
  | write p width =>
    obtain ⟨aligned, write⟩ := Bool.and_eq_true_iff.mp granted
    exact Bool.and_eq_true_iff.mpr ⟨aligned, (op.permissions s p width.bytes).1.trans write⟩
  | fetch p width =>
    obtain ⟨aligned, exec⟩ := Bool.and_eq_true_iff.mp granted
    exact Bool.and_eq_true_iff.mpr ⟨aligned, (exec_perm op s p width).trans exec⟩

private theorem keeps_loaded {base : Addr} {s : CPU} (i : Op) (image : loadedLinked base s)
    (block : s.mem.canExec base blockSize = true) (wrapper : s.mem.canExec (atByte base xorOffset) xorSize = true)
    (safe : (i.accesses s).all (Access.permitted s.mem) = true) : loadedLinked base (i.step s) := by
  have kept (entry : Addr) (n : Nat) (exe : s.mem.canExec entry n = true) (k : Nat) (fit : k < n) :
      (i.step s).mem.read8 (atByte entry k) = s.mem.read8 (atByte entry k) := by
    have exec := (allPerm_true_iff _ _ _ _).mp exe k fit
    change (s.mem.perm (atByte entry k)).x = true at exec
    apply read8_of_cell
    exact i.protected s _ safe (by rw [exec]; simp)
  constructor
  · intro j hi
    rw [block_bytes] at hi
    have read := kept base blockSize block j hi
    exact (congrArg UInt8.ofBitVec read).trans (image.1 j (by simpa only [block_bytes] using hi))
  · intro j hi
    rw [xor_bytes] at hi
    have read := kept (atByte base xorOffset) xorSize wrapper j hi
    exact (congrArg UInt8.ofBitVec read).trans (image.2 j (by simpa only [xor_bytes] using hi))

inductive LinkedExecution (base : Addr) : CPU → List Op → List (List Access) → CPU → Prop where
  | nil (s : CPU) : LinkedExecution base s [] [] s
  | step {s out : CPU} {i : Op} {tail : List Op} {events : List (List Access)}
      (fetched : fetchLinked base s = some i)
      (permitted : (i.accesses s).all (Access.permitted s.mem) = true)
      (later : LinkedExecution base (i.step s) tail events out) :
    LinkedExecution base s (i :: tail) (i.accesses s :: events) out

theorem LinkedPath.execute_fetched {base : Addr} {s out : CPU} {code : List Op}
    (path : LinkedPath base s code out) (image : loadedLinked base s)
    (block : s.mem.canExec base blockSize = true) (wrapper : s.mem.canExec (atByte base xorOffset) xorSize = true)
    (granted : ∀ accesses ∈ observations code s, ∀ a ∈ accesses, a.permitted s.mem = true) :
    LinkedExecution base s code (observations code s) out := by
  induction path with
  | nil => exact .nil _
  | @step s out off i tail pc fits decode _ ih =>
    have safe : (i.accesses s).all (Access.permitted s.mem) = true :=
      List.all_eq_true.mpr (granted _ List.mem_cons_self)
    have keeps := keeps_loaded i image block wrapper safe
    refine .step (fetch_linked_loaded image pc fits decode) safe
      (ih keeps ((exec_perm i s _ _).trans block) ((exec_perm i s _ _).trans wrapper) ?_)
    intro accesses obs a seen
    exact accesses_monotone i s a (granted accesses (List.mem_cons_of_mem _ obs) a seen)

end Crypto.ChaCha20.RISCV64
