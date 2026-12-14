import Proofs.KzgChallenge.X86Cursors

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (localAccesses)

private theorem chunk_span (image : Image) : byteLength (chunks image) = 184 := by
  cases image <;> decide +kernel

private theorem no_data {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 184)
    (live : s.ms = none) (access : localAccesses s i = some [])
    (later : Ready c.authority (step i s) tail) :
    Ready c.authority s (i :: tail) :=
  ⟨live, ⟨[], access, code_byte c pc (chunk_span image ▸ fits), by simp⟩, later⟩

private theorem write_work {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr} (cell : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 184)
    (live : s.ms = none) (room : cell + 8 ≤ 131232)
    (access : localAccesses s i = some [⟨true, scratchData c.cpu + BitVec.ofNat 64 cell, 8⟩])
    (later : Ready c.authority (step i s) tail) :
    Ready c.authority s (i :: tail) := by
  refine ⟨live, ⟨_, access, one_access (code_byte c pc (chunk_span image ▸ fits)) ?_⟩, later⟩
  exact writable_word c (r := workRegion c.cpu) (by simp [exclusiveRegions]) cell room

private theorem read_domain {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr} (cell : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 184)
    (live : s.ms = none) (room : cell + 8 ≤ 16)
    (access : localAccesses s i = some [⟨false, domainBase base + BitVec.ofNat 64 cell, 8⟩])
    (later : Ready c.authority (step i s) tail) :
    Ready c.authority s (i :: tail) := by
  refine ⟨live, ⟨_, access, one_access (code_byte c pc (chunk_span image ▸ fits)) ?_⟩, later⟩
  exact readable_word c (r := domainRegion base) (by simp [sharedRegions]) cell room

set_option maxHeartbeats 5000000 in
theorem metadata_ready {image : Image} {base : Val} (c : Invocation image base)
    (s : Cpu) (pc : s.rip = base + 27#64) (live : s.ms = none)
    (work : s.regs.get .rdx = c.cpu.regs.get .rdx) :
    Ready c.authority s metadataCode := by
  unfold metadataCode
  refine no_data c (off := 27) pc (by decide) live rfl ?_
  rw [move_q _ _ _ _ live]
  refine no_data c (off := 30) (by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl) (by decide) (by exact live) rfl ?_
  rw [move_q _ _ _ _ (by exact live)]
  refine no_data c (off := 33) (by change s.rip + 3#64 + 3#64 = _; rw [pc]; simp [BitVec.add_assoc]) (by decide) (by exact live) rfl ?_
  rw [move_q _ _ _ _ (by exact live)]
  refine no_data c (off := 36) (by change s.rip + 3#64 + 3#64 + 3#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) rfl ?_
  rw [lea_q _ _ _ _ _ (by exact live)]
  have saved : (savedArguments s).regs.get .r13 = scratchData c.cpu := by
    simp (config := {decide := true}) [savedArguments, Regs.get_set_ne, work, scratchData]
  have atStores : (savedArguments s).rip = base + 40#64 := by
    change s.rip + 13#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have shape : X86.run (metadataCode.take 4) s = savedArguments s := saved_arguments s live
  simp only [metadataCode, List.take, X86.run, List.foldl_cons, List.foldl_nil] at shape
  simp (disch := exact live) only [move_q, lea_q] at shape
  rw [shape]
  refine write_work c (off := 40) 0 atStores (by decide) (by exact live) (by decide) ?_ ?_
  · simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.addr, Ea.offset, saved]
  rw [store_imm_q _ _ _ _ _ (by exact live)]
  refine write_work c (off := 48) 8 (by change (savedArguments s).rip + 8#64 = _; rw [atStores, BitVec.add_assoc]; rfl)
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.addr, Ea.offset, saved]
  rw [store_imm_q _ _ _ _ _ (by exact live)]
  refine write_work c (off := 56) 16
    (by change (savedArguments s).rip + 8#64 + 8#64 = _; rw [atStores]; simp [BitVec.add_assoc])
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.addr, Ea.offset, saved]
  trivial

set_option maxHeartbeats 6000000 in
theorem domain_ready {image : Image} {base : Val} (c : Invocation image base)
    (s : Cpu) (pc : s.rip = base + 64#64) (live : s.ms = none)
    (work : s.regs.get .r13 = scratchData c.cpu) :
    Ready c.authority s domainCode := by
  have domain0 : s.rip + 7#64 + 0x4901#64 = domainBase base := by
    rw [pc]
    simpa only [BitVec.add_assoc] using (domain_relocates base).1
  have domain1 : s.rip + 7#64 + 4#64 + 7#64 + 0x48fe#64 = domainBase base + 8#64 := by
    rw [pc]
    simpa only [BitVec.add_assoc] using (domain_relocates base).2
  unfold domainCode
  refine read_domain c (off := 64) 0 pc (by decide) live (by decide) ?_ ?_
  · simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.addr, Ea.offset,
      domain0, BitVec.add_assoc]
  rw [load_rip_q _ _ _ live]
  refine write_work c (off := 71) 24 (by change s.rip + 7#64 = _; rw [pc, BitVec.add_assoc]; rfl)
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp (config := {decide := true}) [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Size.bytes, Ea.addr, Ea.offset, Regs.get_set_ne, work]
  rw [store_reg_q _ _ _ _ _ (by exact live)]
  refine read_domain c (off := 75) 8 (by change s.rip + 7#64 + 4#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Size.bytes, Ea.addr, Ea.offset, BitVec.add_assoc]
    simpa only [BitVec.add_assoc] using domain1
  rw [load_rip_q _ _ _ (by exact live)]
  refine write_work c (off := 82) 32 (by change s.rip + 7#64 + 4#64 + 7#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp (config := {decide := true}) [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Size.bytes, Ea.addr, Ea.offset, Regs.get_set_ne, work]
  rw [store_reg_q _ _ _ _ _ (by exact live)]
  refine write_work c (off := 86) 40
    (by change s.rip + 7#64 + 4#64 + 7#64 + 4#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) (by decide) ?_ ?_
  · simp (config := {decide := true}) [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Size.bytes, Ea.addr, Ea.offset, Regs.get_set_ne, work]
  rw [store_imm_q _ _ _ _ _ (by exact live)]
  refine no_data c (off := 94)
    (by change s.rip + 7#64 + 4#64 + 7#64 + 4#64 + 8#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) rfl ?_
  rw [move_imm_q _ _ _ _ (by exact live)]
  refine write_work c (off := 104) 48
    (by change s.rip + 7#64 + 4#64 + 7#64 + 4#64 + 8#64 + 10#64 = _; rw [pc]; simp [BitVec.add_assoc])
    (by decide) (by exact live) (by decide) ?_ trivial
  simp (config := {decide := true}) [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Size.bytes, Ea.addr, Ea.offset, Regs.get_set_ne, work]

end Crypto.Kzg.Challenge.X86_64
