import Proofs.BlsEthAggregatePubkeys.RISCVSchedule

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (observations observations_append execute DataGrants Op)
open Crypto.BlsEthAggregatePubkeys.Image (riscvInstructions)

set_option maxRecDepth 17000
set_option maxHeartbeats 4200000

theorem join_grants {ops tail : List Op} {s : CPU}
    (one : DataGrants ops s) (two : DataGrants tail (execute ops s)) :
    DataGrants (ops ++ tail) s := by
  induction ops generalizing s with
  | nil => exact two
  | cons x xs ih => exact ⟨one.1,ih one.2 two⟩

def launchTrace (s : CPU) := observations capture s ++ Child.aggregate.events (execute capture s)

theorem launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    launchTrace s = launchTrace t := by
  have cap : observations capture s = observations capture t := by
    rw [capture_bytes,observations_append,observations_append]
    exact capture_public pc sp
  rw [launchTrace,launchTrace,cap]
  have loc : (execute capture s).pc = (execute capture t).pc := by
    rw [(capture_effect s).pc,(capture_effect t).pc,pc]
  simp [Child.events,observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,loc]

theorem launch_path (s : CPU) (code : Loaded (imagesAt s) s.mem)
    (rights : CodeGrants riscvInstructions s.pc s)
    (write : ∀ j : Fin 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val))
      .double).permitted s.mem = true) :
    Replay (imagesAt s) s (launchTrace s) (launch s.pc s) := by
  have data : DataGrants capture s := by
    rw [capture_bytes]
    exact join_grants (save_grants s write) ⟨rfl,rfl,trivial⟩
  have head := fragment_replay (fragments s).1 (s := s) (by change s.pc = s.pc+0#64; simp) code rights data
  have eff := capture_effect s
  exact head.append (Child.aggregate.replay eff.pc (head.keeps_code code)
    ⟨rights.align,by simpa only [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm head.keeps_permissions] using rights.executable⟩)

open Crypto.Baseline
open Crypto.BlsFpFromBytes64.RISCV64 (double_write_window)
open Crypto.ARM64.Imported (canWrite_cells_eq)
open Crypto.BlsG1AddAffine.RISCV64 (WriteWindow)

variable {s : Session} {t : Position}

theorem local_owned (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).exclusive x) :
    (localCPU s t).mem.cells x = t.cpu.mem.cells x :=
  restricted_owned _ _ _ held

theorem Running.writeStack (a : Running s t) (p : Addr) (h : (layoutAt s.cpu).area.Contains p) :
    t.cpu.mem.canWrite p 1 = true :=
  (a.grants p (.inr (.inl h))).1.trans (s.res.writeStack p h)

theorem local_write (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).exclusive x) :
    (localCPU s t).mem.canWrite x 1 = t.cpu.mem.canWrite x 1 := by
  apply canWrite_cells_eq
  intro i hi
  have : i = 0 := by omega
  apply local_owned
  simpa [this] using held

theorem Running.write (a : Running s t) {r : Region} (v : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (inside : ∀ p, r.Contains p → (layoutAt s.cpu).area.Contains p) : WriteWindow r (localCPU s t).mem :=
  double_write_window v aligned (fun x hit =>
    (local_write s t x (.inl (inside x hit))).trans (a.writeStack x (inside x hit)))

def slots (c : CPU) : Region := ⟨c.reg 2#5 - 112#64,112⟩

theorem Session.saved_eq (s : Session) : (layoutAt s.cpu).savedArea = slots s.cpu :=
  s.res.good.saved_eq

theorem Session.saved_valid (s : Session) : (slots s.cpu).Valid := by
  rw [← s.saved_eq]
  exact s.res.good.extent _ _ (by change 3520-112+112 ≤ 3520;decide)

theorem Session.saved_inside (s : Session) (p : Addr) (hit : (slots s.cpu).Contains p) :
    (layoutAt s.cpu).area.Contains p := by
  rw [← s.saved_eq] at hit
  exact s.res.good.inside _ _ (by change 3520-112+112 ≤ 3520;decide) p hit

theorem Session.saved_align (s : Session) : (slots s.cpu).base.toNat % 8 = 0 := by
  change (s.cpu.reg 2#5 - 112#64).toNat % 8 = 0
  have : 3520 ≤ (s.cpu.reg 2#5).toNat := s.res.good.room
  have := s.res.stackAlign
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  omega


noncomputable def initialSaves (s : Session) := (saved (localCPU s s.first)).mem

def Saved (s : Session) (t : Position) := ∀ p, (slots s.cpu).Contains p →
  t.cpu.mem.cells p = (initialSaves s).cells p

def Unchanged (s : Session) (t : Position) :=
  ∀ p, (output s.cpu).Contains p → t.cpu.mem.cells p = s.cpu.mem.cells p

structure Arrived (s : Session) (t : Position) : Prop where
  active : Running s t
  pc : t.cpu.pc = aggregateBase s.cpu.pc
  link : t.cpu.reg 1#5 = s.cpu.pc + 36#64
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  input : t.cpu.reg 10#5 = s.cpu.reg 10#5
  point : t.cpu.reg 11#5 = (layoutAt s.cpu).low
  output : t.cpu.reg 18#5 = s.cpu.reg 11#5
  saved : Saved s t
  unchanged : Unchanged s t

theorem Session.enter (s : Session) :
    ∃ t, Route s s.first (launchTrace (localCPU s s.first)) t ∧ Arrived s t := by
  have run := launch_path (localCPU s s.first) s.begin.live.loaded s.begin.live.exec
    (fun j => s.begin.write s.saved_valid s.saved_align s.saved_inside (8*j.val) (by simp)
      (by change 8*j.val+8 ≤ 112;omega))
  obtain ⟨t,r,v⟩ := s.begin.live.retire run
  have h := launch_effect (localCPU s s.first).pc (localCPU s s.first) rfl
  refine ⟨t,r,s.begin.next r,v.pc.symm.trans h.pc,(v.reg _).symm.trans h.link,
    (v.reg _).symm.trans h.stack,(v.reg _).symm.trans h.input,(v.reg _).symm.trans h.point,
    (v.reg _).symm.trans h.output,?_,?_⟩
  · intro p hit
    rw [← v.owned p (.inl (s.saved_inside p hit))]
    exact congrArg (fun m : Arm64.Memory => m.cells p) h.memory
  · intro p hit
    rw [← v.owned p (.inr hit),h.memory,(save_effect _).memory]
    have delta := Crypto.ARM64.Imported.caller_outside_delta _ s.saved_valid p
      (fun x => s.res.noAlias p ⟨hit,s.saved_inside p x⟩)
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 13 p
      (Nat.le_trans (by decide : 8*13 ≤ 112) delta)).trans (local_owned s s.first p (.inr hit))

end Crypto.BlsEthAggregatePubkeys.RISCV64
