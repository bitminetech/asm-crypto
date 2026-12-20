import Proofs.KzgVerifyBlobKzgProof.RISCVRelease
import Proofs.KzgVerifyBlobKzgProof.RISCVGateReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image
def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

def statusOp (r : Route) : Op := insn (.addi 10 0 (BitVec.ofNat 64 r.toNat)) 2

theorem status_effect (r : Route) (s : CPU) :
    (statusOp r).step s = (s.advance 2).put 10#5 (BitVec.ofNat 64 r.toNat) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

def reportOffset (r : Route) : Nat := match r with
  | .accepted => 192
  | .tooSmall => 224
  | .commitment => 256
  | .proof => 288

theorem status_checked (r : Route) :
    checkFragment (reportOffset r) [statusOp r] = true := by
  cases r <;> decide +kernel

def report (r : Route) (s : CPU) := (s.advance 2).put 10#5 (BitVec.ofNat 64 r.toNat)
def reportEvents (r : Route) (base : Addr) := [[Access.fetch (base + BitVec.ofNat 64 (reportOffset r)) 2]]

theorem report_pc {base : Addr} {s : CPU} {r : Route}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).pc = base + BitVec.ofNat 64 (Wrapper.epilogue r) := by
  change s.pc + 2#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {base : Addr} (r : Route) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s) :
    Replay base s (reportEvents r base) (report r s) := by
  have data : DataGrants [statusOp r] s := by apply DataGrants.no_memory; cases r <;> decide +kernel
  have run := fragment_replay (status_checked r) pc image code data
  have trace : observations [statusOp r] s = [[Access.fetch s.pc 2]] := rfl
  rw [trace,pc] at run
  unfold report
  rw [← status_effect]
  exact run

theorem report_return {base : Addr} (r : Route) {s t : CPU}
    (ps : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (pt : t.pc = base + BitVec.ofNat 64 (reportOffset r)) (stack : s.reg 2#5 = t.reg 2#5)
    (is : CodeLoadedAt base s) (it : CodeLoadedAt base t)
    (es : CodeGrants riscvInstructions base s) (et : CodeGrants riscvInstructions base t)
    (rs : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 0 slot) .double).permitted s.mem = true)
    (rt : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 0 slot) .double).permitted t.mem = true) :
    ∃ events, events.length = 16 ∧ Replay base s events (returned (report r s)) ∧
      Replay base t events (returned (report r t)) := by
  have sp (u : CPU) : (report r u).reg 2#5 = u.reg 2#5 := by
    simp (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance]
  obtain ⟨e,len,a,b⟩ := Wrapper.finish_paired r _ _ (report_pc ps) (report_pc pt)
    (by rw [sp,sp,stack]) ⟨is.bytes,is.readOnly⟩ ⟨it.bytes,it.readOnly⟩
    ⟨es.align,es.executable⟩ ⟨et.align,et.executable⟩ (by rw [sp]; exact rs) (by rw [sp];exact rt)
  exact ⟨_,by rw [List.length_append,len];rfl,
    (report_replay r s ps is es).append a,(report_replay r t pt it et).append b⟩

#print axioms status_effect
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms report_return

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
