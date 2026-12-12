import Proofs.KzgBitReversal.X86Fragments

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline

theorem save_checked : checkFragment 6 (saveAndAllocate) = true := by decide +kernel
theorem entry_guard_checked : checkFragment 20 (entryGuard) = true := by decide +kernel
theorem setup_checked : checkFragment 25 (setup) = true := by decide +kernel
theorem reverse_setup_checked : checkFragment 41 (setupReverse) = true := by decide +kernel
theorem reverse_guard_checked : checkFragment 50 (reverseGuard) = true := by decide +kernel
theorem reverse_data_checked : checkFragment 55 (reverseData ++ [reverseBack]) = true := by decide +kernel
theorem paired_checked : checkFragment 73 (paired) = true := by decide +kernel
theorem addresses_checked : checkFragment 78 (addresses) = true := by decide +kernel
theorem exchange_checked : checkFragment 101 (exchange) = true := by decide +kernel
theorem advance_checked : checkFragment 127 (advance) = true := by decide +kernel
theorem exit_checked : checkFragment 135 (exit) = true := by decide +kernel
theorem transfer_checked : checkFragment 101 (transferCode) = true := by decide +kernel
theorem cursor_checked : checkFragment 113 (cursorCode) = true := by decide +kernel
theorem exchange_branch_checked : checkFragment 125 ([exchangeBranch]) = true := by decide +kernel

theorem entry_guard_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (entryGuard) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem setup_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (setup) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem reverse_setup_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (setupReverse) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem reverse_guard_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (reverseGuard) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem reverse_data_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (reverseData ++ [reverseBack]) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem paired_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (paired) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem addresses_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (addresses) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem advance_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (advance) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem cursor_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority (cursorCode) s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem exchange_branch_without_data (authority : Authority) (s : Cpu) :
    DataGrants authority ([exchangeBranch]) s :=
    ⟨⟨[], rfl, by simp⟩, trivial⟩

end Crypto.KzgBitReversal.X86_64
