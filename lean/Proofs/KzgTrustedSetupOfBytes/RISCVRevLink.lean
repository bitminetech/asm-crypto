import Proofs.KzgTrustedSetupOfBytes.RISCVReverse

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

structure SourceImage (base : Addr) (s : CPU) : Prop where
  image : CodeLoadedAt base s
  code : CodeGrants riscvInstructions base s

theorem SourceImage.same {base : Addr} {s t : CPU} (h : SourceImage base s) (eq : t.mem = s.mem) :
    SourceImage base t := by
  refine ⟨⟨?_,?_⟩,h.code.align,?_⟩
  · rw [eq]; exact h.image.bytes
  · rw [eq]; exact h.image.readOnly
  · rw [eq]; exact h.code.executable

theorem rev_start_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 78#64) (h : SourceImage base s) :
    Replay base s (startLog s.pc) (revStart s) := by
  let ops := reverseStart.map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = startLog s.pc := by
    rw [← (reverse_events s).1]
    rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,startLog] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl <;> simp at hit
  have path := fragment_replay reverse_checked.1 pc h.image h.code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = revStart s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute (reverseStart.map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,rev_start]
  rw [exec,trace] at path
  exact path

theorem rev_check_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 84#64) (h : SourceImage base s) :
    Replay base s (checkLog s.pc) (revCheck s) := by
  let ops := reverseCheck.map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = checkLog s.pc := by
    rw [← (reverse_events s).2.1]
    rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,checkLog] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl; simp at hit
  have path := fragment_replay reverse_checked.2.1 pc h.image h.code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = revCheck s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute (reverseCheck.map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,rev_check]
  rw [exec,trace] at path
  exact path

theorem rev_body_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 86#64) (h : SourceImage base s) :
    Replay base s (bodyLog s.pc) (revBody s) := by
  let ops := reverseBody.map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = bodyLog s.pc := by
    rw [← (reverse_events s).2.2]
    rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,bodyLog] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hit
  have path := fragment_replay reverse_checked.2.2 pc h.image h.code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = revBody s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute (reverseBody.map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,rev_body]
  rw [exec,trace] at path
  exact path

structure Stable (s t : CPU) : Prop where
  mem : t.mem = s.mem
  keep : ∀ r, r ≠ 6#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → t.reg r = s.reg r

theorem Stable.trans {s t u : CPU} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.mem.trans a.mem,fun r i j k m => (b.keep r i j k m).trans (a.keep r i j k m)⟩

theorem start_stable (s : CPU) : Stable s (revStart s) := by
  refine ⟨rfl,?_⟩
  intro r _ a b c
  change (((s.put 12 (s.reg 22)).put 13 12).put 14 0).reg r = _
  by_cases z : r = 0#5
  · subst r; rfl
  simp [Crypto.RISCV64.reg_put,a,b,c,z]

theorem cycle_stable (s : CPU) : Stable s (revBody (revCheck s)) := by
  refine ⟨rfl,?_⟩
  intro r a b c d
  let u := revCheck s
  let v := (u.put 14 (u.reg 14 <<< (1 : Nat))).put 6 (u.reg 12 &&& 1)
  change (((v.put 14 (appendBit (u.reg 12) (u.reg 14))).put 12
    (u.reg 12 >>> (1 : Nat))).put 13 (u.reg 13 - 1)).reg r = _
  by_cases z : r = 0#5
  · subst r; rfl
  simp [v,Crypto.RISCV64.reg_put,a,b,c,d,z]
  rfl

theorem cycle_effect (s : CPU) :
    let t := revBody (revCheck s)
    t.reg 12 = s.reg 12 >>> (1 : Nat) ∧ t.reg 13 = s.reg 13 - 1 ∧
      t.reg 14 = appendBit (s.reg 12) (s.reg 14) := by
  simp (config := {decide := true}) [revBody,revCheck,CPU.reg,CPU.put]

#print axioms SourceImage.same
#print axioms rev_start_linked
#print axioms rev_check_linked
#print axioms rev_body_linked
#print axioms Stable.trans
#print axioms start_stable
#print axioms cycle_stable
#print axioms cycle_effect

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
