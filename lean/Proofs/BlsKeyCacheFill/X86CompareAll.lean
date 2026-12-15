import Proofs.BlsKeyCacheFill.X86Compare
namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

open Crypto.X86_64 (byteView byteView_read64)
theorem Compared.stepWord {s t : Cpu} {acc pc : Val} (h : Compared s t acc pc) (off : Val) (width : Nat) :
    Compared s (execute (compareWord off width) t) (acc ||| differenceAt s off)
      (pc + 4#64 + BitVec.ofNat 64 width + 3#64) := by
  have k := compare_next t h.live off width
  have e : differenceAt t off = differenceAt s off := by rw [differenceAt,h.memory,h.key,h.entry];rfl
  rw [h.value,h.rip,e] at k
  exact ⟨k.rip,k.memory.trans h.memory,k.live,k.stack.trans h.stack,k.index.trans h.index,
    k.cache.trans h.cache,k.stop.trans h.stop,k.keys.trans h.keys,k.key.trans h.key,
    k.entry.trans h.entry,k.value,k.zero⟩

def comparison := compareStart ++ compareWord 0 3 ++ compareWord 8 4 ++
    compareWord 16 4 ++ compareWord 24 4 ++ compareWord 32 4 ++ compareWord 40 4

theorem compare_all (s : Cpu) (live : s.ms = none) :
    Compared s (execute comparison s) (compareAt (byteView s.mem) (s.regs.get .r15) (s.regs.get .r14))
      (s.rip+67#64) := by
  have comp (x y : List Instr) : execute (x ++ y) s = execute y (execute x s) := by
    simp only [execute,List.foldl_append]
  simp only [comparison,comp]
  have h0 := compare_initial s live
  have h1 := h0.stepWord 0 3
  have h2 := h1.stepWord 8 4
  have h3 := h2.stepWord 16 4
  have h4 := h3.stepWord 24 4
  have h5 := h4.stepWord 32 4
  have h6 := h5.stepWord 40 4
  simpa [differenceAt,compareAt,difference,readWords,byteView_read64,BitVec.add_assoc] using h6

theorem compare_end (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+313#64) = true) :
    let t := execute compareEnd s
    t.rip = s.rip + (if s.flags.zf then 313#64 else 6#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [compareEnd,execute,List.foldl_cons,List.foldl_nil]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 6#64 + 307#64) = true
    simpa only [BitVec.add_assoc] using target)]
  simp only [Cc.eval,BitVec.add_assoc,live]
  split <;> exact ⟨rfl,trivial,trivial,trivial⟩

end Crypto.BlsKeyCacheFill.X86_64
