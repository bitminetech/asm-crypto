import Proofs.AES128CTR.X86MixLeafReplay

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect DataPermitted)

def mixSelectorLoad : Instr := loadWord .rdx .rdx 0#64 3

def mixSelector (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdx)

def mixSelected (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rdx (mixSelector s), rip := s.rip + 3#64}

theorem mix_selector_bound : checkFragment .mix 0 [mixSelectorLoad] = true := by decide +kernel

theorem mix_selector_effect (s : Cpu) (live : s.ms = none) :
    execute [mixSelectorLoad] s = mixSelected s := by
  change step mixSelectorLoad s = _
  simpa only [mixSelectorLoad, mixSelected, mixSelector, BitVec.add_zero] using
    load_word_effect s .rdx .rdx 0#64 3 live

theorem mix_selected_reg (s : Cpu) (r : GPR) (h : r ≠ .rdx) :
    (mixSelected s).regs.get r = s.regs.get r :=
  Regs.get_set_ne _ _ _ _ h.symm

theorem mix_selected_mode (s : Cpu) : mixColumnsEnabled (mixSelected s) = (mixSelector s != 0#64) := by
  unfold mixColumnsEnabled mixSelected
  rw [Regs.get_set_same]

def executeMixCall (s : Cpu) : Cpu := executeMix (mixSelected s)

def mixCallEvents (s : Cpu) : List Crypto.X86_64.Event :=
  observations [mixSelectorLoad] s ++ mixLeafEvents (mixSelected s)

theorem mix_selected_pc (base : Val) (s : Cpu) (pc : s.rip = CtrRoutine.mix.address base) :
    (mixSelected s).rip = mixPC base 3 := by
  change s.rip + 3#64 = _
  rw [pc, mix_at base 3]

theorem mix_call_observed (base : Val) (a : Authority) (s : Cpu)
    (pc : s.rip = CtrRoutine.mix.address base) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get .rdx, 8⟩)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : MixLeafAccess base (mixSelected s)) (perms : MixPermissions base a (mixSelected s))
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixCallEvents s) (executeMixCall s) ∧ (mixCallEvents s).length ≤ 509 := by
  have nextLive : (execute [mixSelectorLoad] s).ms = none := by rw [mix_selector_effect s live]; exact live
  have grants : DataGrants a [mixSelectorLoad] s := by
    refine ⟨⟨[⟨false, s.regs.get .rdx, 8⟩], ?_, ?_⟩, trivial⟩
    · simp [mixSelectorLoad, loadWord, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.ChaCha20.X86_64.fromReg, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
    · intro p h
      obtain rfl := List.mem_singleton.mp h
      exact read
  have front := fragment_observed mix_selector_bound (pc.trans (BitVec.add_zero _).symm) code entry grants nextLive
  rw [mix_selector_effect s live] at front
  have target' : canonical ((mixSelected s).mem.readSize .q ((mixSelected s).regs.get .rsp)) = true := by
    rw [mix_selected_reg _ _ (by decide)]
    exact target
  obtain ⟨body, bound⟩ := mix_leaf_observed base a (mixSelected s) (mix_selected_pc base s pc) live target'
    access perms (front.keeps_code entry code) entry
  refine ⟨front.append body, ?_⟩
  simp only [mixCallEvents, List.length_append, observations_length, List.length_singleton]
  omega

theorem mix_call_public_trace (base : Val) {s t : Cpu}
    (same : PublicRegisters [.rdi, .rsp, .rdx, .rsi] s t) (selector : mixSelector s = mixSelector t)
    (pc : s.rip = CtrRoutine.mix.address base) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : MixLeafAccess base (mixSelected s)) (b : MixLeafAccess base (mixSelected t)) :
    mixCallEvents s = mixCallEvents t := by
  have front : observations [mixSelectorLoad] s = observations [mixSelectorLoad] t := by
    simp [observations, mixSelectorLoad, loadWord, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.ChaCha20.X86_64.fromReg, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, same.pc, same.values .rdx (by simp)]
  have after : PublicRegisters [.rdi, .rsp, .rdx, .rsi] (mixSelected s) (mixSelected t) := by
    refine ⟨congrArg (· + 3#64) same.pc, ?_⟩
    intro r h
    by_cases selected : r = .rdx
    · subst r
      simpa only [mixSelected, Regs.get_set_same] using selector
    · rw [mix_selected_reg _ _ selected, mix_selected_reg _ _ selected]
      exact same.values r h
  exact congrArg₂ List.append front (mix_leaf_public_trace base after (mix_selected_pc base s pc) liveS liveT a b)

end Crypto.AES128CTR.X86_64
