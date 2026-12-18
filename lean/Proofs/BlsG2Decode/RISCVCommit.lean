import Proofs.BlsG2Decode.RISCVPublishPath
import Proofs.BlsG2Decode.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restricted_scope)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure Copied (initial s t : CPU) (base : Addr) : Prop where
  pc : t.pc = base + 80#64
  stack : t.reg 2#5 = s.reg 2#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  point : readPoint t.mem (initial.reg 11#5) = readPoint s.mem (pointSlot initial).base
  outside : ∀ p, (scopeAt base initial).protected p → ¬(callerOutput initial).Contains p → t.mem.cells p = s.mem.cells p


variable {base : Addr} {initial : CPU}

theorem source_address (ready : Pending base initial s) :
    s.reg 2 = (pointSlot initial).base :=
  ready.stack.trans (Core.riscv.point_base (initial.reg 2)).symm

theorem publish_bounds (h : CallerMemory initial) (ready : Pending base initial s) :
    PublishReady s := by
  have src : copiedRegion (s.reg 2) 36 = pointSlot initial := by rw [source_address ready]; rfl
  have dst : copiedRegion (s.reg 18) 36 = callerOutput initial := by
    change copiedRegion (s.reg 18#5) 36 = _
    rw [ready.destination]; rfl
  constructor
  · rw [src]; exact point_slot_valid h
  · rw [dst]; exact h.outputValid
  · rw [src, dst]
    exact fun p hit => h.stackOutput p ⟨point_slot_inside h hit.2, hit.1⟩

theorem retire_publish {env : MemorySchedule (scopeAt base initial).protected}
    (pc : s.pc = base + 54#64) (ready : Pending base initial s)
    (h : Resources base initial)
    (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (callerOutput initial).Contains p → s.mem.canWrite p 1 = true)
    (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ n t, Path (scopeAt base initial) env tick m s (publishTrace s) n t ∧ Copied initial s t base := by
  have code := ready.code h env
  have bounds := publish_bounds h.memory ready
  have readOne (p : Addr) (hit : (copiedRegion (s.reg 2) 36).Contains p) : (fullStack initial).Contains p := by
    rw [source_address ready] at hit
    exact point_slot_inside h.memory hit
  have writeOne (p : Addr) (hit : (copiedRegion (s.reg 18) 36).Contains p) : (callerOutput initial).Contains p := by
    change (copiedRegion (s.reg 18#5) 36).Contains p at hit
    rw [ready.destination] at hit; exact hit
  have srcAlign : (s.reg 2).toNat % 8 = 0 := by
    rw [source_address ready]
    exact Geometry.aligned .riscv _ (by have := h.memory.stackAlign; omega) h.memory.room 3488 (by decide) (by decide)
  have dstAlign : (s.reg 18#5).toNat % 8 = 0 := by rw [ready.destination]; exact h.memory.outputAlign
  have extent : (⟨base,byteLength riscvInstructions⟩ : Region).Valid := by
    have fits := code.place.window.noWrap
    change base.toNat + byteLength riscvInstructions ≤ 2^64
    omega
  have codeApart : (copiedRegion (s.reg 18) 36).Disjoint ⟨base,byteLength riscvInstructions⟩ := by
    intro p hit
    exact h.separated p (.inr (writeOne p hit.1)) (.inl ⟨hit.2.1, by have e := hit.2.2; change _ < base.toNat + byteLength riscvInstructions at e; change _ < base.toNat + (byteLength riscvInstructions+2); omega⟩)
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  have exec : s.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp code.place.executable j (by omega)

  obtain ⟨replay, result, gp, tp, unchanged⟩ := publish_path bounds pc code.image ⟨align, exec⟩ extent codeApart
    (fun p hit => read p (readOne p hit)) (fun p hit => write p (writeOne p hit)) srcAlign dstAlign
  let clip := view (scopeAt base initial) s
  have localImage : CodeLoaded (fun p => UInt8.ofBitVec (clip.mem.read8 p)) base riscvInstructions := by
    intro j hj
    change UInt8.ofBitVec ((view (scopeAt base initial) s).mem.read8 _) = _
    rw [view_mem, restricted_read8]
    exact code.image j hj
  have localCode : CodeGrants riscvInstructions base clip :=
    ⟨align, by rw [show clip.mem = _ from view_mem _ _,restricted_exec code.held]; exact exec⟩

  have localBounds : PublishReady clip := ⟨bounds.src, bounds.dst, bounds.apart⟩
  have localReplay := (publish_path (s := clip) localBounds pc localImage localCode extent codeApart
    (fun p hit => BlsG1Uncompress.RISCV64.view_read_byte (.inr (.inl (readOne p hit))) (read p (readOne p hit)))
    (fun p hit => BlsG1Uncompress.RISCV64.view_write_byte (.inr (writeOne p hit)) (write p (writeOne p hit)))
    srcAlign dstAlign).1
  have both : publishTrace clip = publishTrace s := publish_public (s := clip) localBounds bounds rfl rfl rfl
  have owned := localReplay.borrowed_accesses (restricted_scope (scopeAt base initial) s.mem)
  rw [both] at owned
  obtain ⟨n, t, run, view, system, agree⟩ := retire_owned_replay replay owned code h.ram board state
  refine ⟨n, t, ⟨run, view, system, owned⟩, ⟨agree.pc.symm.trans result.next,
    (native_agree_reg agree _).trans result.stack, (native_agree_reg agree _).trans gp,
    (native_agree_reg agree _).trans tp, ?_, ?_⟩⟩
  · have same := point_frame (start := (published s).mem) (final := t.mem)
      (addr := initial.reg 11#5) h.memory.outputValid (fun p hit => (agree.memory p (.inr (.inr hit))).symm)
    have stored := result.point
    rw [source_address ready, show s.reg 18 = initial.reg 11#5 from ready.destination] at stored
    exact same.trans stored
  · exact fun p held out => (agree.memory p held).symm.trans (unchanged p (fun x => out (writeOne p x)))

#print axioms source_address
#print axioms publish_bounds
#print axioms retire_publish

end Crypto.BlsG2Decode.RISCV64
