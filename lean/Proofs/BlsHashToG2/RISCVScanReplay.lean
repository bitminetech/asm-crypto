import Proofs.BlsHashToG2.RISCVBranches
import Proofs.BlsG2Compress.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsG2Compress.RISCV64 (loopCode scanBody scanCode scan_public lift_execute)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (fold_step FoldFacts)

private theorem body_core : scanBody = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep.map Op.core := by decide +kernel

private theorem fold_grants (s : CPU) (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true) :
    DataGrants scanBody s := by
  simp only [scanBody, Crypto.BlsG2Compress.RISCV64.insn, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, List.drop_succ_cons,
    List.drop_zero, List.all_cons, List.all_nil, Bool.and_true, true_and]
  change (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem = true ∧ True
  rw [BitVec.add_zero, read]
  trivial

private theorem count_last (n : Nat) (fits : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change n + 1 = 1 ↔ n = 0
  omega

private theorem scanCode_succ (n : Nat) : scanCode (n+1) = scanBody ++ scanCode n := by
  simp only [scanCode, loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, List.replicate_succ,
    List.flatten_cons, List.map_append, body_core]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem loop_native (base : Addr) (s : CPU) (n : Nat) (fit : n < 2 ^ 64)
    (pc : s.pc = base + 86#64) (count : s.reg 7#5 = BitVec.ofNat 64 n)
    (code : CodeLoadedAt base s) (grants : CodeGrants riscvInstructions base s)
    (reads : ∀ i < n, (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    Replay base s (observations (scanCode n) s)
      (Crypto.Poly1305.RISCV64.execute (loopCode n) s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    have first : (Access.read (s.reg 29#5) .double).permitted s.mem = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reads 0 (by omega)
    have run := fragment_replay scan_shape.2 pc code grants (fold_grants s first)
    let next := Crypto.P256.ModAdd.RISCV64.execute scanBody s
    have effect : FoldFacts s next := by
      change FoldFacts s (Crypto.BlsG2Compress.RISCV64.execute scanBody s)
      rw [body_core, lift_execute]
      exact fold_step s
    have expand : Crypto.Poly1305.RISCV64.execute (loopCode (n+1)) s = Crypto.Poly1305.RISCV64.execute (loopCode n) next := by
      change Crypto.Poly1305.RISCV64.execute (Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep ++ loopCode n) s = _
      rw [Crypto.X25519.Add.RISCV64.execute_append]
      rfl
    have seen : observations (scanCode (n+1)) s = observations scanBody s ++ observations (scanCode n) next := by
      rw [scanCode_succ, Crypto.AES128CTR.RISCV64.observations_append]
      rfl
    rw [expand, seen]
    cases n with
    | zero => simpa [scanCode, loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, observations] using run
    | succ left =>
      have notLast : s.reg 7#5 ≠ 1#64 := by
        rw [count]
        exact fun h => (by omega : left + 1 ≠ 0) ((count_last _ fit).mp h)
      have nextPC : next.pc = base + 86#64 := by rw [effect.pc, if_neg notLast, pc]
      have nextCount : next.reg 7#5 = BitVec.ofNat 64 (left + 1) := by
        rw [effect.count, count, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have nextReads (i : Nat) (inside : i < left + 1) :
          (Access.read (next.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted next.mem = true := by
        rw [effect.memory, effect.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        have off : 8 + 8 * i = 8 * (i + 1) := by omega
        rw [off]
        exact reads (i+1) (by omega)
      have nextGrants : CodeGrants riscvInstructions base next := ⟨grants.align, effect.memory.symm ▸ grants.executable⟩
      exact run.append (ih next (by omega) nextPC nextCount (by obtain ⟨x,y⟩ := code;constructor <;> rw [effect.memory] <;> assumption) nextGrants nextReads)


def scanTrace (s : CPU) := observations scanStart s ++ observations (scanCode 12) (scanReady s)

theorem trace_same {s t : CPU} (pc : s.pc = t.pc) (cursor : s.reg 21#5 = t.reg 21#5) :
    scanTrace s = scanTrace t := by
  have a := scan_prepared s
  have b := scan_prepared t
  have form (u : CPU) : observations scanStart u =
      [[Access.fetch u.pc 4],[Access.fetch (u.pc + 4#64) 2],[Access.fetch (u.pc + 4#64 + 2#64) 2]] := rfl
  have start : observations scanStart s = observations scanStart t := by rw [form,form,pc]
  rw [scanTrace,scanTrace,start,scan_public 12 (s := scanReady s) (t := scanReady t)
    (by rw [a.pc,b.pc,pc]) (by rw [a.cursor,b.cursor,cursor]) (by rw [a.count,b.count])]

theorem scan_replay {base : Addr} (s : CPU) (pc : s.pc = base+78#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (reads : ∀ i < 12, (Access.read (s.reg 21#5 + 1608#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    Replay base s (scanTrace s) (afterScan s) ∧ (scanTrace s).length = 63 := by
  have run := fragment_replay scan_shape.1 pc image entry (by apply DataGrants.no_memory; decide +kernel)
  have setup := scan_prepared s
  have next : CodeLoadedAt base (scanReady s) := by
    obtain ⟨x,y⟩ := image
    constructor <;> rw [setup.memory] <;> assumption
  have grants : CodeGrants riscvInstructions base (scanReady s) :=
    ⟨entry.align,setup.memory.symm ▸ entry.executable⟩
  have loop := loop_native base (scanReady s) 12 (by decide)
    (by rw [setup.pc,pc,BitVec.add_assoc];rfl) setup.count next grants
    (by rw [setup.cursor,setup.memory];exact reads)
  refine ⟨run.append loop,?_⟩
  rw [scanTrace,List.length_append,Crypto.AES128CTR.RISCV64.observations_length,
    Crypto.AES128CTR.RISCV64.observations_length]
  rfl

#print axioms loop_native
#print axioms trace_same
#print axioms scan_replay

end Crypto.BlsHashToG2.RISCV64.Stages
