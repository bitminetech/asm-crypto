import Proofs.BlsG1Uncompress.X86HeaderReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

private theorem header_load_grants (s : Cpu) (rights : Authority)
    (readable : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx)) :
    DataGrants rights [readHeader] s := by
  refine ⟨⟨[⟨false, s.regs.get .rbx, 1⟩], ?_, ?_⟩, trivial⟩
  · simp [readHeader, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  · intro access member p hit
    have eq : access = ⟨false, s.regs.get .rbx, 1⟩ := List.mem_singleton.mp member
    subst access
    obtain ⟨j, bound, rfl⟩ := hit
    have : j = 0 := by change j < 1 at bound; omega
    subst j
    simpa using readable

theorem header_load_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x17#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (readable : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx)) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (step readHeader s) ∧
      HeaderRead s (step readHeader s) ∧ events = observations [readHeader] s := by
  have result := read_header s live
  have active : (execute [readHeader] s).ms = none := result.live
  obtain ⟨events, run⟩ := wrapper_replay header_checked pc image entry
    (header_load_grants s rights readable) active
  exact ⟨events, replay_linked run, result, replay_observes run⟩

private theorem header_load_observations (s : Cpu) :
    observations [readHeader] s = [(s.rip, readHeader, [⟨false, s.regs.get .rbx, 1⟩])] := by
  simp [observations, readHeader, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

theorem paired_header_load {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (readA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx))
    (readB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx)) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (step readHeader a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (step readHeader b) ∧
      HeaderRead a (step readHeader a) ∧ HeaderRead b (step readHeader b) ∧
      (step readHeader a).regs.get .r12 = (step readHeader b).regs.get .r12 := by
  obtain ⟨ea, pathA, resultA, seenA⟩ := header_load_linked a pcA imageA entryA aliveA readA
  obtain ⟨eb, pathB, resultB, seenB⟩ := header_load_linked b pcB imageB entryB aliveB readB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [seenA, seenB, header_load_observations a, header_load_observations b, samePc, sameInput]
  have sameHeader : (step readHeader a).regs.get .r12 = (step readHeader b).regs.get .r12 := by
    rw [resultA.header, resultB.header, sameByte]
  exact ⟨ea, pathA, sameEvents.symm ▸ pathB, resultA, resultB, sameHeader⟩

end Crypto.BlsG1Uncompress.X86_64
