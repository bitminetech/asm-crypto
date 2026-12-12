import Proofs.KzgBlobToPoly.RISCVWrapper

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (observations execute loaded CodeGrants fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

def preCall (s : CPU) := call.step (arguments (tested s))

def prepareTrace (s : CPU) :=
  observations testIndex s ++ observations (operands ++ [call]) (tested s)

private theorem shl_index (j : Nat) :
    BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 5) = BitVec.ofNat 64 32 by decide +kernel,
    ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem call_effect {base : Addr} {s : CPU} (site : s.pc = base + 50#64) :
    call.step s = {s.put 1#5 (base + 54#64) with pc := parserBase base} := by
  change { s.put 1#5 (s.pc + 4#64) with pc := (s.pc + BitVec.ofInt 64 (riscvParserDelta - riscvParserCall)) } = _
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

structure Prepared {base : Addr} (c : Invocation base) (s t : CPU) (i : Nat) : Prop where
  point : AtParser c t i
  ran : Path base s (prepareTrace s) t
  memory : t.mem = s.mem
  cursor : ∀ r ∈ ([9#5, 18#5, 19#5, 20#5, 3#5, 4#5] : List Reg), t.reg r = s.reg r

set_option maxRecDepth 16000 in
theorem prepare {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (cursor : Cursor c s i) (inside : i < c.n) (res : ParserResources c s) :
    Prepared c s (preCall s) i := by
  have site : (tested s).pc = base + 40#64 := by
    rw [test_pc cursor.pc cursor.index cursor.count (Nat.le_of_lt inside) c.count_fits, if_neg (ne_of_lt inside)]
  have supply : CodeGrants riscvInstructions base s :=
    ⟨c.codeAlign .wrapper, (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr (fun i hi =>
      (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (res.executable .wrapper) i (by
        change i < Crypto.Keccak256.byteLength riscvInstructions + 2
        omega))⟩
  obtain ⟨_, head⟩ := fragment_replay fragments_checked.2.1 cursor.pc (res.loaded .wrapper) supply ⟨rfl, trivial⟩
  obtain ⟨code, grants⟩ := head.keeps_code (res.loaded .wrapper) supply
  obtain ⟨_, body⟩ := fragment_replay fragments_checked.2.2.1 site code grants
    ⟨rfl, rfl, rfl, rfl, trivial⟩
  have shape : execute (operands ++ [call]) (tested s) = preCall s := by
    rw [execute_append]
    rfl
  have b : Path base (tested s) (observations (operands ++ [call]) (tested s)) (preCall s) := by
    exact shape ▸ (body.observations_eq ▸ Path.single .wrapper body)
  have a : Path base s (observations testIndex s) (tested s) := head.observations_eq ▸ Path.single .wrapper head
  have callPC : (arguments (tested s)).pc = base + 50#64 := by
    rw [args_effect]
    change (tested s).pc + 10#64 = _
    rw [site, BitVec.add_assoc]
    rfl
  let t := s.advance (if (s.reg 9#5).toNat ≤ (s.reg 20#5).toNat then 24 else 4)
  have after : preCall s =
      { (((t.put 10#5 (s.reg 18#5 + (s.reg 20#5 <<< 5))).put 11#5
          ((s.reg 20#5 <<< 5) + s.reg 19#5)).advance 10).put 1#5 (base + 54#64) with
        pc := parserBase base } := by
    rw [preCall, call_effect callPC, args_effect, test_effect, reg_advance, reg_advance, reg_advance]
  have reg (r : Reg) : (preCall s).reg r =
      ((((t.put 10#5 (s.reg 18#5 + (s.reg 20#5 <<< 5))).put 11#5
          ((s.reg 20#5 <<< 5) + s.reg 19#5)).advance 10).put 1#5 (base + 54#64)).reg r := by
    unfold CPU.reg
    rw [congrArg CPU.regs after]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, a.append b, ?_, ?_⟩
  · rw [after]
  · rw [reg]
    simpa (config := {decide := true}) only [t, reg_put, reg_advance, if_false] using cursor.stack
  · rw [reg]
    simp (config := {decide := true}) only [t, reg_put, reg_advance, if_false, if_true, cursor.output,
      cursor.index, shl_index, valueArea, Crypto.HMACSHA256.regionSlice, valuesArea]
    exact BitVec.add_comm _ _
  · rw [reg]
    simp (config := {decide := true}) only [t, reg_put, reg_advance, if_false, if_true, cursor.input,
      cursor.index, shl_index, valueArea, Crypto.HMACSHA256.regionSlice, valuesArea]
  · rw [reg, reg_put]
    rfl
  · rw [after]
    rfl
  · intro r used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [reg]
    all_goals simp (config := {decide := true}) only [t, reg_put, reg_advance, if_false]

end Crypto.Kzg.BlobToPoly.RISCV64
