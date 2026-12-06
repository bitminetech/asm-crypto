import Proofs.Ed25519PublicKey.X86CallerSHAUpdateDescriptor

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

structure SHAUpdateCopyFront (base : Val) (auth : Authority) (s : Cpu) : Prop where
  descriptor : UpdateAccess base auth (updateSaved s) updateDescriptorCode
  noPartial : UpdateAccess base auth (updateDescriptor s) updateNoPartialCode
  noBlocks : UpdateAccess base auth (updateSkippedPartial s) updateNoBlocksCode
  args : UpdateAccess base auth (updateSkippedBlocks s) updateCopyArgsCode
  text : loaded updateImage base (updateCopyStart s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedUpdateCopyFront_fromMemory {base : Val} {auth : Authority} {s : Cpu}
    (start : SHAUpdateSaveMemory base auth s) (entry : SHAUpdateDescriptorMemory base auth (updateSaved s))
    (data : SeedUpdateData s) : SHAUpdateCopyFront base auth s := by
  let desc := updateDescriptor s
  let part := updateSkippedPartial s
  let blocks := updateSkippedBlocks s
  have effects := seedUpdate_control s data
  have a := updateDescriptor_effect (updateSaved s) entry.live
  have descriptor := seedUpdate_descriptorFromMemory entry
  have descText := fragment_keepsText descriptor entry.code entry.text
  have descPC : desc.rip = base + 47#64 := by
    rw [show desc.rip = _ from effects.partialPC, start.pc]
  have empty : desc.regs.get .r13 = 0#64 := by rw [show desc.regs.get .r13 = _ from a.count, data.count]; rfl
  have b : UpdateGuardView desc part 79#64 :=
    updateNoPartial_effect desc a.live empty (by rw [effects.partialPC, BitVec.add_assoc]; exact data.noPartialPC)
  have noPartial : UpdateAccess base auth desc updateNoPartialCode :=
    fragmentPlacement_fromText (off := 47) (by decide +kernel) descPC descText entry.code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ b.live
  have partText := fragment_keepsText noPartial entry.code descText
  have partPC : part.rip = base + 126#64 := by rw [show part.rip = _ from effects.blocksPC, start.pc]
  have c : UpdateGuardView part blocks 30#64 :=
    updateNoBlocks_effect part b.live (b.length.trans (a.length.trans data.length))
      (by rw [effects.blocksPC, BitVec.add_assoc]; exact data.noBlocksPC)
  have noBlocks : UpdateAccess base auth part updateNoBlocksCode :=
    fragmentPlacement_fromText (off := 126) (by decide +kernel) partPC partText entry.code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ c.live
  have blocksText := fragment_keepsText noBlocks entry.code partText
  have blocksPC : blocks.rip = base + 156#64 := by rw [show blocks.rip = _ from effects.argsPC, start.pc]
  have d := updateCopyArgs_effect blocks c.live
  have args : UpdateAccess base auth blocks updateCopyArgsCode :=
    fragmentPlacement_fromText (off := 156) (by decide +kernel) blocksPC blocksText entry.code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ d.live
  exact ⟨descriptor, noPartial, noBlocks, args, fragment_keepsText args entry.code blocksText⟩

end Crypto.Ed25519.PublicKey.X86_64
