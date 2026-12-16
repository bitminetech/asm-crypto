import Proofs.KzgCosetFft.RISCVShiftCall
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

structure Shifting {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (u : CPU) (tick : Nat) (m : Machine) : Prop where
  h : ShiftEntry base s u
  image : ShiftImage base s
  board : ScalarBoard m
  state : StateAgrees m u

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : Machine} (a : Shifting c env u tick m)

def Shifting.child : ShiftVals.RISCV64.Invocation (shiftBase base) := a.h.call c a.image

def Shifting.Run (events : List (List Access)) (last : Machine) (out : CPU) :=
  ShiftVals.RISCV64.Nested.Run (parent := scope base s) a.child env.schedule tick m events last out

include a

theorem Shifting.scheduled_code (i : ShiftVals.RISCV64.Image) :
    ScheduledCode env.schedule i.bytes (i.address (shiftBase base)) u := by
  have held (j : Nat) (hj : j < byteLength i.bytes + 2) :
      (scope base s).protected (i.address (shiftBase base) + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inl ⟨i,caller_region_contains_offset _ (a.image.valid i) j hj⟩)))
  refine ⟨a.h.loaded c a.image i,a.h.placement c a.image i,fun j hj => held j (by omega),?_⟩
  intro n t h
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _
    (fun j hj => (env.schedule.preserves n t _ (held j hj)).symm)).trans h

theorem Shifting.pair {t v : CPU} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : Machine} (b : Shifting d e v n z)
    (sp : s.reg 2#5 = t.reg 2#5) (req : args s = args t) :
    ∃ x y l r events, a.Run events l x ∧ b.Run events r y ∧
      events.length ≤ ShiftVals.RISCV64.stepBound (args s).n := by
  have dir : backward s = backward t := congrArg Request.inverse req
  have same : ShiftVals.RISCV64.SamePublic a.child.borrowed b.child.borrowed := by
    refine ⟨congrArg Request.n req,?_,?_,?_,?_,?_⟩
    · change u.reg 2#5 = v.reg 2#5
      rw [a.h.stack,b.h.stack,sp]
    · change u.reg 10#5 = v.reg 10#5
      rw [a.h.vals,b.h.vals,req]
    · change u.reg 11#5 = v.reg 11#5
      rw [a.h.count,b.h.count,req]
    · change u.reg 12#5 = v.reg 12#5
      rw [a.h.source,b.h.source,dir]
    · change u.reg 1#5 = v.reg 1#5
      rw [a.h.link,b.h.link,dir]
  obtain ⟨_,_,events,bound,left,right,f,r,g,q⟩ := ShiftVals.RISCV64.paired same
  obtain ⟨_,_,leftRun⟩ := ShiftVals.RISCV64.Nested.run (parent := scope base s) a.child env.schedule tick m
    (a.h.protect c) (a.h.use c) env.ram a.board a.state a.scheduled_code left f r
  obtain ⟨_,_,rightRun⟩ := ShiftVals.RISCV64.Nested.run (parent := scope base t) b.child e.schedule n z
    (b.h.protect d) (b.h.use d) e.ram b.board b.state b.scheduled_code right g q
  exact ⟨_,_,_,_,events,leftRun,rightRun,bound.le⟩

variable {events : List (List Access)} {last : Machine} (run : a.Run events last out)
include run

theorem Shifting.Run.shifted : Shifted (args s) u.mem out.mem := by
  intro i hi
  have y := run.values i hi
  change (readLimbs out.mem (valueArea (u.reg 10#5) (args s).n i).base).value =
    encodeValue (decodeValue (readLimbs u.mem (valueArea (u.reg 10#5) (args s).n i).base).value *
      Fr.powNat (decodeValue (readLimbs u.mem (ShiftVals.RISCV64.factorArea u).base).value) i) at y
  rw [a.h.factor_value c,a.h.vals] at y
  exact y

theorem Shifting.Run.keep (p : Addr) (held : (scope base s).protected p)
    (stack : ¬(ShiftVals.RISCV64.stackArea u).Contains p) (data : ¬(poly s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p held (fun hit => hit.elim stack (fun y => data (a.h.state ▸ y)))

theorem Shifting.Run.saved (p : Addr) (hit : (saves s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.keep a p (.inr (.inl (c.saves_inside p hit))) (a.h.stack_away c p hit)
    (fun q => c.stackPoly p ⟨c.saves_inside p hit,q⟩)

theorem Shifting.Run.fixed (p : Addr) (hit : fixedRegion base s p) : out.mem.cells p = s.mem.cells p :=
  (run.keep a p (.inl hit) (fun f => c.stackFixed p (a.h.stack_inside c p f) hit)
    (fun q => c.polyFixed p q hit)).trans (a.h.fixed p hit)

end Crypto.Kzg.CosetFft.RISCV64
