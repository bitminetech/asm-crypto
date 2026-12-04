import Proofs.AES128GHASH.X86.PublicFragments

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copyByte_step copyByte_empty)

private theorem rep_trace (s t : Cpu) (pc : s.rip = t.rip)
    (src : s.regs.get .rsi = t.regs.get .rsi) (dst : s.regs.get .rdi = t.regs.get .rdi)
    (counter : s.regs.get .rcx = t.regs.get .rcx)
    (liveS : s.ms = none) (liveT : t.ms = none) (dfS : s.flags.df = false) (dfT : t.flags.df = false)
    (n : Nat) : observePath (List.replicate n copyByte) s = observePath (List.replicate n copyByte) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : accesses s copyByte = accesses t copyByte := by
      change some (if s.regs.get .rcx = 0#64 then [] else _) =
        some (if t.regs.get .rcx = 0#64 then [] else _)
      rw [counter, src, dst]
    have rest : observePath (List.replicate n copyByte) (X86.step copyByte s) =
        observePath (List.replicate n copyByte) (X86.step copyByte t) := by
      by_cases empty : s.regs.get .rcx = 0#64
      · rw [copyByte_empty _ liveS empty, copyByte_empty _ liveT (counter.symm.trans empty)]
        exact ih _ _ (congrArg (· + 2#64) pc) src dst counter liveS liveT dfS dfT
      · rw [copyByte_step _ liveS dfS empty, copyByte_step _ liveT dfT (fun h => empty (counter.trans h))]
        refine ih _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact pc
        · simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, src]
        · simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, dst]
        · simp (config := {decide := true}) only [Regs.get_set_same, counter]
        · exact liveS
        · exact liveT
        · exact dfS
        · exact dfT
    simp only [List.replicate_succ, observePath, head, pc, rest]

theorem rep_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {left right : List Event} (pc : s.rip = t.rip)
    (src : s.regs.get .rsi = t.regs.get .rsi) (dst : s.regs.get .rdi = t.regs.get .rdi)
    (counter : s.regs.get .rcx = t.regs.get .rcx)
    (liveS : s.ms = none) (liveT : t.ms = none) (dfS : s.flags.df = false) (dfT : t.flags.df = false)
    {n : Nat} (pathS : Replay base a s (List.replicate n copyByte) left outS)
    (pathT : Replay base b t (List.replicate n copyByte) right outT) : left = right := by
  rw [pathS.observations, pathT.observations]
  exact rep_trace s t pc src dst counter liveS liveT dfS dfT n

#print axioms rep_public
end AES128GHASH.X86_64
