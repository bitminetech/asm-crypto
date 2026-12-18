import Proofs.BlsAggregate.RISCVAdmission
import Proofs.BlsG2Uncompress.RISCVAmbientResult

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.BlsFp6Mul.RISCV64 (view_register)
open Crypto.BlsG2Uncompress.RISCV64 (Scheduled OwnedEvents)
open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def SailExecution (c : Call base) (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, Retirement env.schedule 0 env.machine c.cpu events final out ∧
    Scheduled env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure ScheduledResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  status : out.reg 10#5 = BlsAggregate.status (entries c.cpu)
  value : ∀ p, reference (entries c.cpu) = .ok p → outputBytes out.mem (output c.cpu).base = p
  failure : BlsAggregate.status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.reg 1#5
  stackRestored : out.reg 2#5 = c.cpu.reg 2#5

  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5

private theorem view_owned_cells (scope : BorrowScope) (s : CPU) (p : Addr)
    (owned : scope.exclusive p) : (view scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem output_cells {base : Addr} (c : Call base) {m n : Arm64.Memory}
    (same : ∀ p, (output c.cpu).Contains p → m.cells p = n.cells p) :
    outputBytes m (output c.cpu).base = outputBytes n (output c.cpu).base := by
  apply Vector.ext
  intro i fits
  simp only [outputBytes,Vector.getElem_ofFn]
  let p := (output c.cpu).base + BitVec.ofNat 64 i
  have hit : (output c.cpu).Contains p :=
    caller_region_contains_offset _ c.invocation.placed.dest i (by exact fits)
  exact congrArg UInt8.ofBitVec (read8_of_cell p (same p hit))

private theorem header_eq {base : Addr} (c : Call base) : header c.localCPU = header c.cpu := by
  simp only [header,Header.read,listBase,Call.localCPU,view_mem,view_register,restricted_read64]

private theorem entries_eq {base : Addr} (c : Call base) : entries c.localCPU = entries c.cpu := by
  unfold entries
  rw [header_eq]
  unfold Header.signatures
  apply congrArg (fun f : Nat → EthLib.Cryptography.Bls.BLSSignature => List.map f (List.range (header c.cpu).count))
  funext i
  simp only [Header.signatureAt,readMemoryBytes,Call.localCPU,view_mem,restricted_read8]

private theorem same_local {base : Addr} {a b : Call base} (same : SamePublic a.cpu b.cpu) :
    SamePublic a.localCPU b.localCPU :=
  ⟨⟨same.pc,same.stack,(header_eq a).trans (same.layout.trans (header_eq b).symm),same.dest⟩,
    same.input,same.link,(entries_eq a).trans (same.signatures.trans (entries_eq b).symm)⟩


theorem realize (c : Call base) (env : c.Environment) (path : Run c.localCPU e s)
    (r : SerialResult c.localCPU s) :
    ∃ out, SailExecution c env e out ∧ ScheduledResult c out ∧ OwnedEvents (scopeAt base c.cpu) e := by
  have owned := path.walk.borrowed (restricted_scope (scopeAt base c.cpu) c.cpu.mem)
  obtain ⟨raw,n,out,seen,frame,run,final,sys,agree⟩ :=
    path.walk.retire (env := env.schedule) env.ram 0 (full := c.cpu) rfl (.refl _ _) env.board env.initial
  have reg (j : Crypto.RISCV64.Reg) : out.reg j = s.reg j := by
    rw [seen, view_register];simp only [CPU.reg,agree.registers]
  have pc : out.pc = s.pc := by rw [seen,view_pc,agree.pc]
  have input := entries_eq c
  refine ⟨out,⟨n,run.retirement,run,final,sys⟩,⟨(reg _).trans (r.status.trans (congrArg status input)),
    ?_,?_,?_,pc.trans r.pc,(reg _).trans r.stackRestored,fun j => (reg _).trans (r.saved j),
    (reg _).trans (path.fixed _ (by decide)),(reg _).trans (path.fixed _ (by decide))⟩,owned⟩
  · intro sig ok
    have value := r.post.value sig (by rw [input];exact ok)
    rw [seen] at value
    have eq : outputBytes out.mem (output c.cpu).base = outputBytes raw.mem (output c.cpu).base :=
      output_cells c (fun x h => (agree.memory x (.inr (.inr h))).symm)
    have kept := output_cells c (fun x h => view_owned_cells (scopeAt base c.cpu) raw x (.inr h))
    exact eq.trans (kept.symm.trans value)
  · intro bad x hx
    have keep := r.post.failure (by rw [input];exact bad) x hx
    rw [seen] at keep
    exact (agree.memory x (.inr (.inr hx))).symm.trans
      ((view_owned_cells (scopeAt base c.cpu) raw x (.inr hx)).symm.trans
        (keep.trans (view_owned_cells (scopeAt base c.cpu) c.cpu x (.inr hx))))
  · intro x held offStack offOutput
    exact (agree.memory x held).symm.trans (frame x (fun h => h.elim offStack offOutput))

theorem scheduled_pair (a d : Call base) (left : a.Environment) (right : d.Environment)
    (same : SamePublic a.cpu d.cpu) :
    ∃ ev u v, ev.length ≤ instructionBound a.cpu ∧ SailExecution a left ev u ∧ SailExecution d right ev v ∧
      ScheduledResult a u ∧ ScheduledResult d v ∧ OwnedEvents (scopeAt base a.cpu) ev ∧
      OwnedEvents (scopeAt base d.cpu) ev := by
  obtain ⟨_,_,ev,x,y,h,px,py⟩ := paired_serial (a.resources left) (d.resources right) (same_local same)
  obtain ⟨u,sa,ra,oa⟩ := realize a left x px
  obtain ⟨v,sb,rb,ob⟩ := realize d right y py
  rw [instructionBound,entries_eq] at h
  exact ⟨ev,u,v,h,sa,sb,ra,rb,oa,ob⟩

#print axioms realize
#print axioms scheduled_pair

end Crypto.BlsAggregate.RISCV64
