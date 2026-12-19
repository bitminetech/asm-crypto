import Proofs.Secp256k1Sign.RISCVRejected

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar public_fragment projectAll observations observations_append)
open Crypto.Poly1305.RISCV64 (publicPath PublicFlow)

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000

private theorem stack_flow {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    PublicFlow [2#5] s t := by
  refine ⟨pc, ?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  exact sp

theorem save_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations saveCode s = observations saveCode t := by
  have cert : ((projectAll saveCode).bind fun ops => publicPath ops [2#5]) = some [2#5] := by
    decide +kernel
  exact (public_fragment (stack_flow pc sp) cert).1

theorem restore_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations restoreCode s = observations restoreCode t := by
  let loads := restoreCode.take 14
  have cert : ((projectAll loads).bind fun ops => publicPath ops [2#5]) = some [2#5] := by
    unfold loads; decide +kernel
  have checked := public_fragment (stack_flow pc sp) cert
  have split : restoreCode = loads ++ [scalar .ret 2] := by unfold loads; decide +kernel
  rw [split, observations_append, observations_append, checked.1]
  change _ ++ [[Access.fetch (execute loads s).pc 2]] = _ ++ [[Access.fetch (execute loads t).pc 2]]
  rw [checked.2.pc]

theorem pointers_public {s t : CPU} (pc : s.pc = t.pc) :
    observations pointers s = observations pointers t := by
  simp (config := {decide := true}) [pointers, observations, scalar, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

attribute [local irreducible] execute observations

theorem key_trace {s t : CPU} (pc : s.pc = t.pc) (key : s.reg 9 = t.reg 9)
    (base : s.reg 25 = t.reg 25) :
    observations (loadInput .key ++ gate) s = observations (loadInput .key ++ gate) t := by
  have a := read_input .key s
  have b := read_input .key t
  have table : (execute (loadInput .key) s).reg 25 = (execute (loadInput .key) t).reg 25 := by
    rw [a.saved _ (by decide) (by decide) (by decide) (by decide) (by decide),
      b.saved _ (by decide) (by decide) (by decide) (by decide) (by decide), base]
  have next : (execute (loadInput .key) s).pc = (execute (loadInput .key) t).pc := by rw [a.pc,b.pc,pc]
  rw [observations_append, observations_append, input_public .key pc key, gate_public next table]

theorem prefix_public {base : Addr} {s t : CPU} (c : Initial base s) (d : Initial base t)
    (sp : s.reg 2 = t.reg 2) (key : s.reg 10 = t.reg 10) :
    observations prefixCode s = observations prefixCode t := by
  have pc := c.pc.trans d.pc.symm
  have fp : (execute saveCode s).pc = (execute saveCode t).pc := by
    rw [(save_effect s).2.1,(save_effect t).2.1,pc]
  have ps := pointed_effect c
  have pt := pointed_effect d
  have back := key_trace (ps.pc.trans pt.pc.symm) (ps.key.trans (key.trans pt.key.symm))
    (ps.table.trans pt.table.symm)
  unfold pointed framed at back
  rw [prefixCode, List.append_assoc (saveCode ++ pointers), observations_append _ _ s,
    observations_append _ _ t, run_append, run_append, back, observations_append saveCode pointers s, observations_append saveCode pointers t,
    save_public pc sp, pointers_public fp]

theorem rejected_pair {base : Addr} {s t : CPU} (c : Initial base s) (d : Initial base t)
    (sp : s.reg 2 = t.reg 2) (key : s.reg 10 = t.reg 10)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    observations prefixCode s ++ observations restoreCode (tested s) =
      observations prefixCode t ++ observations restoreCode (tested t) ∧
    Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨ps,rs⟩ := rejected_returns c badS
  obtain ⟨pt,rt⟩ := rejected_returns d badT
  have stack : (tested s).reg 2 = (tested t).reg 2 := by rw [(decision c).stack,(decision d).stack,sp]
  exact ⟨congrArg₂ List.append (prefix_public c d sp key)
    (restore_public (ps.trans pt.symm) stack), rs, rt⟩

end Crypto.Secp256k1.Sign.RISCV64
