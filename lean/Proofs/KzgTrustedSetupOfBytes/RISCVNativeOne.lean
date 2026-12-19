import Proofs.BlsG1Uncompress.RISCVAmbientPair
import Proofs.BlsG2Uncompress.RISCVRootStable
import Proofs.BlsG2Uncompress.RISCVParserFixed

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsG1Uncompress.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_pc)

variable {a b s t : CPU} {base : Addr}

structure ReturnedTo (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  message : t.reg 18#5 = s.reg 18#5
  signature : t.reg 19#5 = s.reg 19#5
  work : t.reg 20#5 = s.reg 20#5
  output : t.reg 21#5 = s.reg 21#5
  index : t.reg 22#5 = s.reg 22#5
  offset : t.reg 23#5 = s.reg 23#5


structure ParseRun (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  run : LinkedRun base s e t
  image : CallerImage base s
  owned : ∀ row ∈ e, ∀ op ∈ row, Crypto.Baseline.CallAccess (scope base s) (Crypto.RISCV64.memoryEvent op)
  stable : BlsG2Uncompress.RISCV64.Stable s t
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  fixed : BlsG2Uncompress.RISCV64.Fixed s t

structure ParseAnswer (s t : CPU) : Prop where
  returned : ReturnedTo s t
  status : t.reg 10#5 = BlsG1Uncompress.status (callerBytes s)
  point : ∀ p, BlsG1Uncompress.reference (callerBytes s) = some p →
    readPoint t.mem (s.reg 11#5) = p


structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  memory : CallerMemory s
  image : CallerImage base s
  ram : ∀ p, (scope base s).protected p → RAMWindow p 1
  writable : OutputWritable s
  link : (s.reg 1#5 &&& ~~~(1#64)) = s.reg 1#5

theorem sqrt_stable {e : List (List Access)} (path : BlsFpSqrt.RISCV64.Standard.Native base s e t) :
    BlsG2Uncompress.RISCV64.Stable s t := by
  induction path with
  | done => exact .refl _
  | block _ _ _ front _ ih => exact (BlsG2Uncompress.RISCV64.poly_stable front).trans ih
  | power front _ ih => exact (BlsG2Uncompress.RISCV64.power_stable front).trans ih

theorem stable {e : List (List Access)} (path : LinkedRun base s e t) :
    BlsG2Uncompress.RISCV64.Stable s t := by
  induction path with
  | nil => exact .refl _
  | mixed front _ ih =>
    exact BlsG2Uncompress.RISCV64.Stable.trans
      ⟨funext front.perm,front.keeps_read,front.readonly_cell⟩ ih
  | sqrt front _ ih => exact (sqrt_stable front).trans ih

theorem parse_full (x : Invocation base s) {e : List (List Access)}
    (path : LinkedRun base (proofView base s) e t)
    (h : SerialResult s t) (abi : SerialABI s t) :
    ∃ u, ParseRun base s e u ∧ ParseAnswer s u := by
  obtain ⟨u,run,seen,frame⟩ := path.restore (scope base s) s rfl
  have r := h.restore_view seen
  have control := abi.same_control (by rw [seen,view_pc]) (fun i => by rw [seen,view_register])
  refine ⟨u,⟨run,x.image,path.borrowed (BlsFp6Mul.RISCV64.restricted_scope _ _),stable run,frame,?_⟩,⟨⟨control.address.trans x.link,r.stack,control.saved 2,control.saved 3,
    control.saved 4,control.saved 5,control.saved 6,control.saved 7,control.saved 8⟩,r.status,r.coordinates⟩⟩
  intro reg mem
  apply run.fixed_register (caller_images x.image)
  simpa only [Fixed,List.mem_cons,List.not_mem_nil,or_false] using mem

theorem parser_native (x : Invocation base a) (y : Invocation base b) (same : SamePublic a b) :
    ∃ e u v, e.length ≤ instructionBound ∧ ParseRun base a e u ∧ ParseRun base b e v ∧
      ParseAnswer a u ∧ ParseAnswer b v := by
  obtain ⟨_,_,_,n,l,r,sa,sb,la,lb⟩ := serial_paired x.pc y.pc same x.memory y.memory x.image y.image
    x.ram y.ram (fun _ => x.writable) (fun _ => y.writable)
  obtain ⟨u,first,left⟩ := parse_full x l sa la
  obtain ⟨v,last,right⟩ := parse_full y r sb lb
  exact ⟨_,u,v,n,first,last,left,right⟩

#print axioms sqrt_stable
#print axioms stable
#print axioms parse_full
#print axioms parser_native

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1
