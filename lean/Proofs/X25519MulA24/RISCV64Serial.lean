import Proofs.X25519MulA24.RISCV64Fold

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (Words Words.bytes addLastCarry38)
open Crypto.X25519.Add.RISCV64
  (scalar execute_append resultWords memoryWords writeWords flagValue)

open Crypto.Poly1305.RISCV64 (Op)

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute (stores ++ returnCode) s
    out.mem = writeWords s (s.reg 11#5) (resultWords s) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 := by
  simp (config := {decide := true}) [stores, returnCode, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    writeWords, resultWords]
  simp [Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.write]

private theorem sequence (s : CPU) :
    execute program s =
      execute (stores ++ returnCode) (execute foldLast (execute foldTop (execute scale s))) := by
  simp only [program, body, List.append_assoc, execute_append]

private theorem stored_memory {s t : CPU} (same : s.mem = t.mem) (p : Addr) (w : Words) :
    writeWords s p w = writeWords t p w := by
  simp only [writeWords, same]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem serial (s : CPU) :
    let input := memoryWords s (s.reg 10#5)
    let answer := result input
    let out := execute program s
    out.mem = writeWords s (s.reg 11#5) answer ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 ∧ RepresentsScale input.bytes answer.bytes := by
  let wide := execute scale s
  let first := execute foldTop wide
  let last := execute foldLast first
  let input := memoryWords s (s.reg 10#5)
  let folded := reduceWide (scaleLimbs input)
  obtain ⟨scaled, keepScale⟩ := scale_effect s
  obtain ⟨reduce, factorSet, keepFirst⟩ := fold_top_effect wide
  let encode (p : Words × Bool) : Words × Crypto.X25519.Add.Word := (p.1, flagValue p.2)
  have combined : (resultWords first, first.reg 5#5) = encode folded :=
    reduce.trans (congrArg (encode ∘ reduceWide) scaled)
  have carry : first.reg 5#5 = flagValue folded.2 := congrArg Prod.snd combined
  obtain ⟨lastFolded, keepLast⟩ := fold_last_effect first folded.2 factorSet carry
  have pair : (resultWords first, folded.2) = folded :=
    (congrArg (fun w => (w, folded.2)) (congrArg Prod.fst combined)).trans Prod.mk.eta
  have written : resultWords last = result input := lastFolded.trans (congrArg addLastCarry38 pair)
  obtain ⟨store, ret, status⟩ := stores_effect last
  have memLive : last.mem = s.mem := keepLast.1.trans (keepFirst.1.trans keepScale.1)
  have dest : last.reg 11#5 = s.reg 11#5 :=
    (keepLast.2 _ (by decide)).trans ((keepFirst.2 _ (by decide)).trans (keepScale.2 _ (by decide)))
  have link : last.reg 1#5 = s.reg 1#5 :=
    (keepLast.2 _ (by decide)).trans ((keepFirst.2 _ (by decide)).trans (keepScale.2 _ (by decide)))
  dsimp only
  rw [sequence s]
  exact ⟨store.trans ((congrArg₂ (writeWords last) dest written).trans (stored_memory memLive _ _)),
    ret.trans (congrArg (fun pc : Addr => pc &&& ~~~(1#64)) link), status, result_reference input⟩

end Crypto.X25519.MulA24.RISCV64
