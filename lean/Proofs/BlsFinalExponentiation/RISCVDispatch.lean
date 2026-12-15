import Proofs.BlsFinalExponentiation.RISCVArguments
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked publicPath sized_phase_public sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay Loaded checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def segment (st : Stage) := arguments st.site ++ [call st.site st.call]

def entered (st : Stage) (s : CPU) := (call st.site st.call).step (callArguments st.site s)

def checked (st : Stage) := sizedPhaseChecked 8 [] [] (segment st) && publicPath (segment st)

set_option maxRecDepth 16000 in
theorem public_sites : stages.all checked = true := by decide +kernel

theorem observations_public {st : Stage} {s t : CPU} (pc : s.pc = t.pc) (ok : checked st = true) :
    observations (segment st) s = observations (segment st) t := by
  obtain ⟨forms,straight⟩ := Bool.and_eq_true_iff.mp ok
  exact sized_phase_public forms straight pc (by intro r h; cases h)

private theorem call_reg (site : Site) (offset : Nat) (s : CPU) (r : Reg)
    (notLink : r ≠ 1#5) : ((call site offset).step s).reg r = s.reg r := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [reg_put, if_neg notLink]
  split
  · rename_i h
    rw [h, reg_zero]
  · rfl

private theorem call_link (site : Site) (offset : Nat) (s : CPU) :
    ((call site offset).step s).reg 1#5 = s.pc + 4#64 := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  rw [reg_put, if_neg (by decide), if_pos rfl]

structure Pointers (l : Layout) (s : CPU) : Prop where
  dst : s.reg 9#5 = l.result
  src : s.reg 18#5 = l.input
  work : s.reg 19#5 = l.work
  table : s.reg 20#5 = l.table

theorem Pointers.address {l : Layout} {s : CPU} (h : Pointers l s) (a : Argument) :
    s.reg (baseReg a) + BitVec.ofNat 64 a.offset = a.address l := by
  cases a <;> rename_i i <;> cases i <;>
    simp only [baseReg, Argument.address, Argument.base] <;>
    apply congrArg (· + _) <;> first | exact h.src | exact h.dst | exact h.work | exact h.table

structure Located (base : Addr) (l : Layout) (st : Stage) (t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 st.site.op.riscvDelta
  link : t.reg 1#5 = base + BitVec.ofNat 64 st.next
  pointers : Pointers l t
  first : t.reg 10#5 = st.site.arg0.address l
  middle : t.reg 11#5 = st.site.arg1.address l
  last : ∀ a, st.site.arg2 = some a → t.reg 12#5 = a.address l

theorem dispatch {base : Addr} {l : Layout} {st : Stage} {s : CPU}
    (ptr : Pointers l s) (pc : s.pc = base + BitVec.ofNat 64 st.start)
    (loaded : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 4)
    (ok : checked st = true) (code : checkFragment riscvInstructions st.start (segment st) = true) :
    Replay riscvInstructions base s (observations (segment st) s) (entered st s) ∧
      Located base l st (entered st s) ∧ (entered st s).mem = s.mem ∧
      (∀ i, i ≠ 1#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 31#5 → (entered st s).reg i = s.reg i) := by
  let t := callArguments st.site s
  have eff := prepare st.site s
  have atCall : t.pc = base + BitVec.ofNat 64 st.call := by
    rw [eff.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, stride]
  have keep (i : Reg) (a : i ≠ 1#5) (b : i ≠ 10#5) (c : i ≠ 11#5) (d : i ≠ 12#5) (e : i ≠ 31#5) :
      (entered st s).reg i = s.reg i :=
    (call_reg st.site st.call t i a).trans (eff.keep i b c d e)
  refine ⟨?_, ⟨call_pc st.site atCall, ?_, ?_, ?_, ?_, ?_⟩, eff.mem, keep⟩
  · have forms := (Bool.and_eq_true_iff.mp ok).1
    have run := fragment_replay code pc loaded grants
      (sized_phase_grants ⟨(by intro r h; cases h), (by intro r h; cases h)⟩ forms)
    have stop : Crypto.P256.ModAdd.RISCV64.execute (segment st) s = entered st s := by
      change runDecoded (arguments st.site ++ [call st.site st.call]) s = _
      rw [run_append]
      rfl
    rwa [stop] at run
  · change ((call st.site st.call).step t).reg 1#5 = _
    rw [call_link, atCall, next, BitVec.add_assoc, ← BitVec.ofNat_add]
  · refine ⟨(keep 9#5 ?_ ?_ ?_ ?_ ?_).trans ptr.dst, (keep 18#5 ?_ ?_ ?_ ?_ ?_).trans ptr.src,
      (keep 19#5 ?_ ?_ ?_ ?_ ?_).trans ptr.work, (keep 20#5 ?_ ?_ ?_ ?_ ?_).trans ptr.table⟩ <;> decide
  · exact (call_reg st.site st.call t 10#5 (by decide)).trans (eff.src.trans (ptr.address _))
  · exact (call_reg st.site st.call t 11#5 (by decide)).trans (eff.middle.trans (ptr.address _))
  · intro a hit
    exact (call_reg st.site st.call t 12#5 (by decide)).trans ((eff.last _ hit).trans (ptr.address _))

end Crypto.BlsFinalExponentiation.RISCV64
