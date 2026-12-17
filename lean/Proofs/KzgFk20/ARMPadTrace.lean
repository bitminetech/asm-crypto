import Proofs.KzgFk20.ARMPadAccess
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

variable {d : Pad}

structure SamePad (o u : State) (c d : Pad) : Prop where
  pc : o.pc = u.pc
  sp : o.sp = u.sp
  left : c.Rights
  right : d.Rights
  src : c.src = d.src
  dst : c.dest = d.dest

theorem AtWord.copy_trace (x : AtWord o c s i j off) (y : AtWord u d t i j off) (p : SamePad o u c d)
    (axis : i = 0 ∨ i = 6) (hj : j+1 < 6) :
    decodedEvents copyPair s = decodedEvents copyPair t ∧ (decodedEvents copyPair s).length = 2 := by
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,p.pc]
  have src : s.readReg64 .x11 = t.readReg64 .x11 := by
    rw [x.src (by omega),y.src (by omega)]
    simp only [Pad.source,p.src]
  have dst : s.readReg64 .x12 = t.readReg64 .x12 := by
    rw [x.dst,y.dst,Pad.target,Pad.target,p.dst]

  have sp : s.sp = t.sp := by rw [x.kept.r0,y.kept.r0,p.sp]
  have a := x.write p.left (by omega)
  have b := y.write p.right (by omega)
  refine copyPair_public pc sp src dst ?_ ?_ ?_ ?_ a.1 a.2 b.1 b.2
  · rw [x.mem,x.src (by omega)];exact p.left.afterRead _ _ (by omega)
  · rw [x.mem,x.src (by omega),c.src_next];exact p.left.afterRead _ _ hj
  · rw [y.mem,y.src (by omega)];exact p.right.afterRead _ _ (by omega)
  · rw [y.mem,y.src (by omega),d.src_next];exact p.right.afterRead _ _ hj

theorem AtWord.clear_trace (x : AtWord o c s 12 j off) (y : AtWord u d t 12 j off) (p : SamePad o u c d)
    (hj : j+1 < 6) :
    decodedEvents zeroPair s = decodedEvents zeroPair t ∧ (decodedEvents zeroPair s).length = 1 := by
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,p.pc]
  have dst : s.readReg64 .x12 = t.readReg64 .x12 := by
    rw [x.dst,y.dst,Pad.target,Pad.target,p.dst]

  have sp : s.sp = t.sp := by rw [x.kept.r0,y.kept.r0,p.sp]
  have a := x.write p.left (by omega)
  have b := y.write p.right (by omega)
  exact zeroPair_public pc sp dst a.1 a.2 b.1 b.2

end Crypto.Kzg.Fk20.ARM64
