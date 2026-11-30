import Proofs.ChaCha20.RISCV64CopyGrants

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (allPerm_true_iff)

private def wrapperSite (site : Nat × Op) : Bool :=
  decide (site.1 % 2 = 0 ∧ site.1 + site.2.width ≤ xorSize)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem wrapper_sites : (xorCode.map (List.all · wrapperSite)).getD false = true := by
  decide +kernel

private theorem wrapper_extent {off : Nat} {op : Op}
    (known : Crypto.Keccak256.instructionAt xorCode off = some op) :
    off % 2 = 0 ∧ off + op.width ≤ xorSize := by
  unfold Crypto.Keccak256.instructionAt at known
  obtain ⟨sites, code, lookup⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨site, found, value⟩ := Option.bind_eq_some_iff.mp lookup
  have exactSite : site = (off, op) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj value)
  have check := wrapper_sites
  rw [code] at check
  simpa only [exactSite, wrapperSite, decide_eq_true_eq] using
    List.all_eq_true.mp check site (List.mem_of_find?_eq_some found)

theorem linked_extent {off : Nat} {op : Op} (decoded : linkedDecode off = some op) :
    (off % 2 = 0 ∧ off + op.width ≤ blockSize) ∨
      (xorOffset ≤ off ∧ (off - xorOffset) % 2 = 0 ∧ off - xorOffset + op.width ≤ xorSize) := by
  cases known : decodeAt off with
  | some chosen =>
    have same := Option.some.inj (by simpa only [linkedDecode, known, Option.orElse_some] using decoded)
    exact .inl (block_decoded_site (same ▸ known)).1
  | none =>
    by_cases present : xorOffset ≤ off
    · have chosen : Crypto.Keccak256.instructionAt xorCode (off - xorOffset) = some op := by
        simpa [linkedDecode, known, present] using decoded
      exact .inr ⟨present, wrapper_extent chosen⟩
    · simp [linkedDecode, known, present] at decoded

private theorem step_fetch_permitted {base : Addr} {off : Nat} {cpu : CPU} {op : Op}
    (pos : cpu.pc = atByte base off) (decoded : linkedDecode off = some op) (align : base.toNat % 2 = 0)
    (block : cpu.mem.canExec base blockSize = true)
    (wrapper : cpu.mem.canExec (atByte base xorOffset) xorSize = true) :
    (Access.fetch cpu.pc op.width).permitted cpu.mem = true := by
  rcases linked_extent decoded with core | body
  · exact block_fetch_granted align block off op.width pos core.1 core.2
  · obtain ⟨after, even, fit⟩ := body
    have pc : cpu.pc = atByte (atByte base xorOffset) (off - xorOffset) := by
      rw [pos, atByte_add, Nat.add_sub_of_le after]
    have start : (atByte base xorOffset).toNat % 2 = 0 := by
      rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have off : xorOffset = 960 := rfl
      rw [off]
      omega
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    · rw [pc, atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro j hi
      rw [pc]
      change (cpu.mem.perm (atByte (atByte (atByte base xorOffset) (off - xorOffset)) j)).x = true
      rw [atByte_add]
      exact (allPerm_true_iff _ _ _ _).mp wrapper _ (by omega)

private theorem accesses_parts (i : Op) (s : CPU) :
    i.accesses s = .fetch s.pc i.width :: (i.accesses s).drop 1 := by
  cases i with
  | core op => cases op <;> rfl
  | addImmediateWord => rfl

private theorem exec_keeps (i : Op) (s : CPU) (p : Addr) (n : Nat) :
    (i.step s).mem.canExec p n = s.mem.canExec p n := by
  simp only [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (i.perm s)]

theorem LinkedPath.instruction_grants {base : Addr} {s out : CPU} {code : List Op}
    (path : LinkedPath base s code out) (align : base.toNat % 2 = 0)
    (block : s.mem.canExec base blockSize = true)
    (wrapper : s.mem.canExec (atByte base xorOffset) xorSize = true) :
    ∀ e ∈ observations code s, ∀ a ∈ e, (∃ p n, a = .fetch p n) → a.permitted s.mem = true := by
  induction path with
  | nil => simp only [observations, List.not_mem_nil, false_implies, implies_true]
  | @step s out off op tail pc fits code path ih =>
    intro e he a ha fetch
    rcases List.mem_cons.mp he with rfl | after
    · have shape (op : Op) (s : CPU) (a : Access) (h : a ∈ op.accesses s) :
          (∃ p n, a = .fetch p n) → a = .fetch s.pc op.width := by
        intro fetched
        obtain ⟨p, n, rfl⟩ := fetched
        cases op with
        | addImmediateWord => exact List.mem_singleton.mp h
        | core i =>
          cases i with
          | sub | lui | jal => exact List.mem_singleton.mp h
          | scalar i =>
            rcases i with ⟨i, width⟩
            cases i <;>
              simpa [Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using h
      rw [shape op s a ha fetch]
      exact step_fetch_permitted pc code align block wrapper
    · have forwarded := ih ((exec_keeps op s _ _).trans block) ((exec_keeps op s _ _).trans wrapper) e after a ha fetch
      obtain ⟨p, n, rfl⟩ := fetch
      have stable : (Access.fetch p n).permitted (op.step s).mem = (Access.fetch p n).permitted s.mem := by
        simp only [Access.permitted, exec_keeps]
      exact stable.symm.trans forwarded

theorem data_observed {code : List Op} {s : CPU} {events : List Access} {a : Access}
    (seen : events ∈ observations code s) (present : a ∈ events)
    (data : ∀ p n, a ≠ .fetch p n) : a ∈ dataObservations code s := by
  induction code generalizing s with
  | nil => contradiction
  | cons op tail ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · apply List.mem_append_left
      rw [accesses_parts op s] at present
      exact (List.mem_cons.mp present).resolve_left (data _ _)
    · exact List.mem_append_right _ (ih later)

theorem LinkedPath.replay {base : Addr} {s out : CPU} {code : List Op}
    (path : LinkedPath base s code out) (image : loadedLinked base s) (align : base.toNat % 2 = 0)
    (block : s.mem.canExec base blockSize = true)
    (wrapper : s.mem.canExec (atByte base xorOffset) xorSize = true)
    (data : ∀ a ∈ dataObservations code s, a.permitted s.mem = true) :
    LinkedExecution base s code (observations code s) out := by
  apply path.execute_fetched image block wrapper
  intro events e a h
  by_cases fetch : ∃ p n, a = .fetch p n
  · exact path.instruction_grants align block wrapper events e a h fetch
  · exact data a (data_observed e h (fun p n eq => fetch ⟨p, n, eq⟩))

end Crypto.ChaCha20.RISCV64
