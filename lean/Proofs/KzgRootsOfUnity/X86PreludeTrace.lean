import Proofs.KzgRootsOfUnity.X86DataSequences
import Proofs.KzgRootsOfUnity.X86Enter
import Proofs.KzgRootsOfUnity.X86Shift
import Proofs.KzgFrInverse.X86Public

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrInverse.X86_64 (powerFrame frame_public power_frame_effect power_frame_pc)

theorem entry_events_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (enter ++ [bsr]) s = publicEvents (enter ++ [bsr]) t := by
  have saved : publicEvents powerFrame s = publicEvents powerFrame t := by
    rw [publicEvents_regular (by decide +kernel), publicEvents_regular (by decide +kernel)]
    exact frame_public saveSlots 72 ls lt pc stack
  simp only [enter, List.append_assoc, publicEvents_append, saved, power_frame_effect _ ls, power_frame_effect _ lt]
  have left : (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).rip =
      (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame t).rip := by rw [power_frame_pc, power_frame_pc, pc]
  let ops := [Crypto.Poly1305.X86_64.move .rbx .rdi, Crypto.Poly1305.X86_64.move .rbp .rsi, bsr]
  change publicEvents powerFrame t ++ publicEvents ops (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s) =
    publicEvents powerFrame t ++ publicEvents ops (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame t)
  have mods (u : Cpu) (live : u.ms = none) :
      publicEvents ops u =
      [(u.rip, Crypto.Poly1305.X86_64.move .rbx .rdi, []),
       (u.rip + 3#64, Crypto.Poly1305.X86_64.move .rbp .rsi, []), (u.rip + 6#64, bsr, [])] := by
    let m := step (Crypto.Poly1305.X86_64.move .rbx .rdi) u
    let n := step (Crypto.Poly1305.X86_64.move .rbp .rsi) m
    have mEff := Crypto.Poly1305.X86_64.move_effect u .rbx .rdi live
    have ml : m.ms = none := by dsimp only [m]; rw [mEff]; exact live
    have nEff := Crypto.Poly1305.X86_64.move_effect m .rbp .rsi ml
    have mPc : m.rip = u.rip + 3#64 := by dsimp only [m]; rw [mEff]
    have nPc : n.rip = u.rip + 6#64 := by dsimp only [n]; rw [nEff]; change m.rip + 3#64 = _; rw [mPc, BitVec.add_assoc]; rfl
    change [(u.rip, _, ([] : List DataAccess)), (m.rip, _, []), (n.rip, bsr, [])] = _
    rw [mPc, nPc]
  have al : (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).ms = none :=
    (Crypto.Kzg.FrInverse.X86_64.power_frame_live s).trans ls
  have bl : (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame t).ms = none :=
    (Crypto.Kzg.FrInverse.X86_64.power_frame_live t).trans lt
  rw [mods _ al, mods _ bl, left]

theorem loads_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : (execute exponentLoads s).ms = none) (lt : (execute exponentLoads t).ms = none) :
    publicEvents exponentLoads s = publicEvents exponentLoads t := by
  apply observe_linear (Rel := fun _ _ => True) trivial pc ls lt (by decide +kernel)
  intro i hit u v loc _ _ _
  simp only [exponentLoads, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact ⟨by
    change some [DataAccess.mk false (u.rip + 7#64 + _) 8] = some [DataAccess.mk false (v.rip + 7#64 + _) 8]
    rw [loc], trivial⟩

theorem shifts_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : (execute exponentShift s).ms = none) (lt : (execute exponentShift t).ms = none) :
    publicEvents exponentShift s = publicEvents exponentShift t := by
  apply pure_observe _ (by decide +kernel) pc ls lt
  intro op hit u
  simp only [exponentShift, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> rfl

theorem stores_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : (execute exponentStores s).ms = none) (lt : (execute exponentStores t).ms = none) :
    publicEvents exponentStores s = publicEvents exponentStores t := by
  apply observe_linear (Rel := fun u v => u.regs.get .rsp = v.regs.get .rsp) stack pc ls lt (by decide +kernel)
  intro i hit u v _ a b same
  simp only [exponentStores, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    · simp [rootAccesses, storeWord, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same]
    · rw [store_effect _ _ _ _ a, store_effect _ _ _ _ b]
      exact same

theorem call_events {s t : Cpu} (delta : Int) (site : Nat) (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents [nearCall delta site] s = publicEvents [nearCall delta site] t := by
  change [(s.rip, nearCall delta site, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
  change _ = [(t.rip, nearCall delta site, [DataAccess.mk true (t.regs.get .rsp - 8#64) 8])]
  rw [pc, stack]

theorem generator_call_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) s =
      publicEvents (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) t := by
  have sa := generator_args s ls
  have ta := generator_args t lt
  have a : (execute prepareGenerator s).ms = none := sa ▸ ls
  have b : (execute prepareGenerator t).ms = none := ta ▸ lt
  have head := pure_observe (ops := prepareGenerator) (s := s) (t := t) (by
    intro i h u
    simp only [prepareGenerator, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl) (by decide) pc a b
  have frontPC : (execute prepareGenerator s).rip = (execute prepareGenerator t).rip := by
    rw [sa, ta]; exact congrArg (· + 10#64) pc
  have frontSP : (execute prepareGenerator s).regs.get .rsp = (execute prepareGenerator t).regs.get .rsp := by
    rw [sa, ta]
    simpa (config := {decide := true}) [Regs.get_set_ne] using stack
  rw [publicEvents_append, publicEvents_append, head, call_events _ _ frontPC frontSP]

end Crypto.Kzg.RootsOfUnity.X86_64
