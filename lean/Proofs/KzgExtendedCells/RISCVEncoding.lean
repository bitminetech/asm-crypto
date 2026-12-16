import Proofs.KzgExtendedCells.RISCVEncodeCall
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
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
open Crypto.Kzg.BatchInverse (slot)
open Crypto.Kzg.Fft (cells Represents)
open EthLib.Cryptography.Bls (Fr)

structure Encoding {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (u : CPU) (i : Nat) (tick : Nat) (m : Machine) : Prop where
  h : EncoderEntry base s u i
  image : EncoderImage base s
  board : ScalarBoard m
  state : StateAgrees m u

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m : Machine} (a : Encoding c env u i tick m)

def Encoding.child : FrToBytes.RISCV64.Invocation (encodeBase base) := a.h.call c a.image
def Encoding.Run (events : List (List Access)) (last : Machine) (out : CPU) :=
  FrToBytes.RISCV64.Nested.Run (parent := scope base s) a.child env.schedule tick m events last out

include a

theorem Encoding.scheduled_code (r : FrToBytes.RISCV64.Image) :
    ScheduledCode env.schedule r.bytes (r.address (encodeBase base)) u := by
  have held (j : Nat) (hj : j < byteLength r.bytes + 2) :
      (scope base s).protected (r.address (encodeBase base) + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr ⟨_,encoder_image_listed r,
      caller_region_contains_offset _ (c.poolValid _ (encoder_image_listed r)) j hj⟩)))
  refine ⟨a.h.loaded c r,a.h.code_place c env r,fun j hj => held j (by omega),?_⟩
  intro n t h
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _
    (fun j hj => (env.schedule.preserves n t _ (held j hj)).symm)).trans h

theorem Encoding.pair {t v : CPU} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : Machine} (b : Encoding d e v i n z)
    (stack : s.reg 2#5 = t.reg 2#5) (arr : poly s = poly t) (dst : output s = output t) :
    ∃ x y events l r, a.Run events l x ∧ b.Run events r y := by
  have same : FrToBytes.RISCV64.SamePublic a.child b.child := by
    refine ⟨?_,?_,?_,?_⟩
    · change u.reg 2#5 = v.reg 2#5
      rw [a.h.stack,b.h.stack,stack]
    · change u.reg 10#5 = v.reg 10#5
      rw [a.h.source,b.h.source,arr]
    · change u.reg 11#5 = v.reg 11#5
      rw [a.h.target,b.h.target,dst]
    · change u.reg 1#5 = v.reg 1#5
      rw [a.h.link,b.h.link]
  obtain ⟨left,_,_,leftRun⟩ := FrToBytes.RISCV64.Nested.run (parent := scope base s) a.child env.schedule tick m
    (a.h.protect c) (a.h.use c) env.ram a.board a.state a.scheduled_code
  obtain ⟨right,_,_,rightRun⟩ := FrToBytes.RISCV64.Nested.run (parent := scope base t) b.child e.schedule n z
    (b.h.protect d) (b.h.use d) e.ram b.board b.state b.scheduled_code
  have eq := FrToBytes.RISCV64.Nested.public_events same leftRun.fixed rightRun.fixed
  subst right
  exact ⟨_,_,_,_,_,leftRun,rightRun⟩

variable {events : List (List Access)} {last : Machine} (run : a.Run events last out)
include run

theorem Encoding.Run.advance {x : Vector Fr 8192}
    (data : Represents (cells (poly s) u.mem) x) (w : Written (output s) u.mem x i) :
    Written (output s) out.mem x (i+1) := by
  apply Written.advance c.outputValid rfl w a.h.fit data
  · rw [cells,cells,← a.h.input_eq,← a.h.output_eq]
    exact run.result.bytes
  · intro p hp off
    have held : (scope base s).protected p := .inr (.inr (.inr (.inr hp)))
    have noStack (f : (FrToBytes.RISCV64.stackRegion u).Contains p) : False :=
      c.stackOutput p ⟨a.h.stack_inside c p f,hp⟩
    have noOut (q : (FrToBytes.RISCV64.outputRegion u).Contains p) : False := off (a.h.output_eq ▸ q)
    exact (run.kept p held (fun hit => hit.elim noOut noStack))

theorem Encoding.Run.preserve (p : Addr) (hp : (scope base s).protected p)
    (stack : ¬(FrToBytes.RISCV64.stackRegion u).Contains p) (outputOff : ¬(output s).Contains p) :
    out.mem.cells p = u.mem.cells p := by
  have noOut (q : (FrToBytes.RISCV64.outputRegion u).Contains p) : False := outputOff (a.h.output_inside c p q)
  exact run.kept p hp (fun hit => hit.elim noOut stack)

end Crypto.Kzg.ExtendedCells.RISCV64
