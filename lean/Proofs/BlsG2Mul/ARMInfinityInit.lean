import Proofs.BlsG2Mul.ARMReplay
import Proofs.BlsG2Mul.ARMZero
import Proofs.BlsG1Mul.ARMInfinityInit
import Proofs.BlsG1Mul.ARMOneValue

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.BlsG1Mul.ARM64 (oneCode one_frame one_native_saved pool destination)

inductive InitSite where | start | round | finish deriving DecidableEq

namespace InitSite
def pos : InitSite → Nat | .start => 44 | .round => 188 | .finish => 396
def dst : InitSite → BitVec 12 | .start => 0 | .round | .finish => 288
def delta (k : InitSite) := BitVec.ofNat 64 (39976-k.pos)
def deltaY (k : InitSite) := BitVec.ofNat 64 (39976-(k.pos+52))

def code (k : InitSite) : List Instr :=
  oneCode k.delta k.dst ++ BlsG1Mul.ARM64.zeroCode (k.dst+48) ++
  oneCode k.deltaY (k.dst+96) ++ zeroCode (k.dst+144)

theorem checked (k : InitSite) : checkStraightLine program k.pos k.code = true := by
  cases k <;> decide +kernel

def realX (k : InitSite) (s : State) := runDecoded (oneCode k.delta k.dst) s
def initX (k : InitSite) (s : State) := runDecoded (BlsG1Mul.ARM64.zeroCode (k.dst+48)) (k.realX s)
def realY (k : InitSite) (s : State) := runDecoded (oneCode k.deltaY (k.dst+96)) (k.initX s)
def done (k : InitSite) (s : State) := runDecoded (zeroCode (k.dst+144)) (k.realY s)

structure Grants (k : InitSite) (s : State) : Prop where
  first : WordGrants s.mem (pool s k.delta) (destination s k.dst) 6
  imag : ∀ i : Fin 6, (k.realX s).mem.canWrite (destination (k.realX s) (k.dst+48) +
    BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true
  second : WordGrants (k.initX s).mem (pool (k.initX s) k.deltaY) (destination (k.initX s) (k.dst+96)) 6
  zeros : ∀ i : Fin 18, (k.realY s).mem.canWrite (destination (k.realY s) (k.dst+144) +
    BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true

theorem frame (k : InitSite) (s : State) (g : k.Grants s) :
    (k.done s).sp = s.sp ∧ (k.done s).status = s.status ∧
    (k.done s).pc = s.pc+128#64 ∧ RegisterFrame nativeSaved s (k.done s) := by
  have x := one_frame s k.delta k.dst g.first
  have a := BlsG1Mul.ARM64.zero_output (k.realX s) (k.dst+48) g.imag
  have y := one_frame (k.initX s) k.deltaY (k.dst+96) g.second
  have z := zero_output (k.realY s) (k.dst+144) g.zeros
  have rx := one_native_saved s k.delta k.dst
  have ra := BlsG1Mul.ARM64.zero_saved (k.realX s) (k.dst+48)
  have ry := one_native_saved (k.initX s) k.deltaY (k.dst+96)
  have rz := zero_saved (k.realY s) (k.dst+144)
  refine ⟨z.stack.trans (y.1.trans (a.stack.trans x.1)),
    z.live.trans (y.2.1.trans (a.live.trans x.2.1)), ?_, ((rx.trans ra).trans ry).trans rz⟩
  unfold done
  rw [z.pc, realY, y.2.2, initX, a.pc, realX, x.2.2]
  simp only [BitVec.add_assoc]
  rfl

theorem replay (k : InitSite) {base : BitVec 64} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 k.pos)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (g : k.Grants s) :
    LinkedExecution base s (decodedEvents k.code s) (k.done s) := by
  have same : runDecoded k.code s = k.done s := by
    simp only [code, done, realX, realY, initX, run_append]
  rw [← same]
  exact fragment k.checked pc loaded (same ▸ (k.frame s g).2.1.trans live)

#print axioms checked
#print axioms frame
#print axioms replay
end InitSite
end Crypto.BlsG2Mul.ARM64
