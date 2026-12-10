import Proofs.BlsFpPow.RISCVStandardPurePath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000 in
theorem OneSite.prepare_fetch (site : OneSite) :
    ∀ op ∈ site.prepare, FetchLinear op := by
  cases site <;>
    intro op h <;>
    simp only [OneSite.prepare, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

set_option maxRecDepth 16000 in
theorem input_prepare_fetch : ∀ op ∈ inputPointers, FetchLinear op := by
  intro op h
  simp only [inputPointers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

set_option maxRecDepth 16000 in
private theorem one_prepare_layout (site : OneSite) :
    (addresses site.prepare site.offset).map parse = site.prepare.map some ∧
      site.offset % 2 = 0 ∧ site.offset + (site.prepare.map Op.width).sum ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  cases site <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem input_prepare_layout :
    (addresses inputPointers 96).map parse = inputPointers.map some ∧
      96 + (inputPointers.map Op.width).sum ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  decide +kernel

theorem OneSite.prepare_serial {base : Addr} (site : OneSite) (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (code : Code base s)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations site.prepare s) (execute site.prepare s) ∧
      PreparedSeed s (execute site.prepare s) (14 + site.width) (oneAddress base) (s.reg 2#5 + site.destination) := by
  obtain ⟨checked, aligned, extent⟩ := one_prepare_layout site
  have granted := fetch_linear c site.prepare site.offset s pc aligned extent placed site.prepare_fetch
  exact ⟨checked_fragment checked code placed granted, one_pointers site s base pc⟩

theorem input_prepare_serial {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 96) (code : Code base s)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations inputPointers s) (execute inputPointers s) ∧
      PreparedSeed s (execute inputPointers s) 8 (s.reg 10#5) (s.reg 2#5 + 96#64) := by
  have granted := fetch_linear c inputPointers 96 s pc (by decide) input_prepare_layout.2 placed input_prepare_fetch
  exact ⟨checked_fragment input_prepare_layout.1 code placed granted, input_pointers s⟩

end Crypto.BlsFpPow.RISCV64.Standard
