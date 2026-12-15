import Proofs.Secp256k1ECDH.RISCVMulRun
import Proofs.Secp256k1PointAffine.RISCVResult

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.PublicKey (valid generator)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.Secp256k1.PointAdd.RISCV64 (pointAt residues)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion_aligned frame_base_end)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000

def affineEntered (s : CPU) := execute (affineArguments ++ [callAffine]) s

theorem affine_call_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    [Prefix s] (c : Invocation base s) (front : Replay (imagesAt base) s events t) (pc : t.pc = base + 460#64) :
    Replay (imagesAt base) t (observations (affineArguments ++ [callAffine]) t) (affineEntered t) := by
  have own : DataGrants (affineArguments ++ [callAffine]) t := ⟨rfl, rfl, rfl, trivial⟩
  change Replay (imagesAt base) t _ (execute (affineArguments ++ [callAffine]) t)
  exact fragment_replay (child_edges_checked base).2 pc
    (front.keeps_code c.loaded) (front.keeps_exec (c.executable .main)) own

theorem mul_return_pc {base : Addr} {s t : CPU} {p : PointMul.Point} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true) (result : PointMul.RISCV64.Result (mulEntered s) t p) :
    t.pc = base + 460#64 := result.pc.trans (mul_entered c yes).link

theorem mul_return_stack {base : Addr} {s t : CPU} {p : PointMul.Point} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true) (result : PointMul.RISCV64.Result (mulEntered s) t p) :
    t.reg 2#5 = s.reg 2#5 - 400#64 :=
  result.stack.trans ((mul_entered c yes).stack.trans (prepared_stack c yes))

theorem mul_return_outside {base : Addr} {s t : CPU} {p : PointMul.Point}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (result : PointMul.RISCV64.Result (mulEntered s) t p) (q : Addr) (away : ¬(frame s).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  obtain ⟨fr, _, _, dst⟩ := mulCallRegions c yes
  have frFit : 0 + 992 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
  have dstFit : 1120 + 96 ≤ (frame s).bytes := by change 1216 ≤ 1392; decide
  have preserved := result.outside q
    (fun hit => away (regionSlice_inside _ _ _ c.memoryRead.valid frFit _ (fr ▸ hit)))
    (fun hit => away (regionSlice_inside _ _ _ c.memoryRead.valid dstFit _ (dst ▸ hit)))
  rw [preserved, (mul_entered c yes).memory]
  exact setup_outside c yes q away

theorem affine_regions {base : Addr} {s t : CPU} {p : PointMul.Point}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (result : PointMul.RISCV64.Result (mulEntered s) t p) :
    PointAffine.RISCV64.stackBuffer (affineEntered t) = regionSlice (frame s) 592 400 ∧
    PointAffine.RISCV64.inputBuffer (affineEntered t) = regionSlice (frame s) 1120 96 ∧
    PointAffine.RISCV64.outputBuffer (affineEntered t) = regionSlice (frame s) 1216 64 := by
  have left := mul_return_stack c yes result
  have next := enter_affine (mul_return_pc c yes result)
  refine ⟨affine_frame_slice (next.stack.trans left), ?_, ?_⟩
  · exact congrArg (fun a => (⟨a, 96⟩ : Region)) (next.point.trans (local_base left 128).symm)
  · exact congrArg (fun a => (⟨a, 64⟩ : Region)) (next.output.trans (local_base left 224).symm)

theorem affine_input_point {base : Addr} {s t : CPU} {p : PointMul.Point}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (result : PointMul.RISCV64.Result (mulEntered s) t p) :
    pointAt (affineEntered t) (PointAffine.RISCV64.inputBuffer (affineEntered t)).base = residues p := by
  obtain ⟨_, inputArea, _⟩ := affine_regions c yes result
  obtain ⟨_, _, _, prevArea⟩ := mulCallRegions c yes
  have kept : (affineEntered t).mem = t.mem := (enter_affine (mul_return_pc c yes result)).memory
  have original := result.value
  rw [prevArea] at original
  rw [inputArea]
  unfold pointAt
  rw [kept]
  exact original

theorem affine_canonical {base : Addr} {s t : CPU} {p : PointMul.Point}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (result : PointMul.RISCV64.Result (mulEntered s) t p) :
    ∀ i : Fin 3, PointAffine.RISCV64.inputValue (affineEntered t) i < PointAffine.prime := by
  intro i
  have coordinates := affine_input_point c yes result
  have limited : i.val < 3 := i.isLt
  have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases choices with a | a | a
  · have key : (readLimbs (affineEntered t).mem (PointAffine.RISCV64.inputBuffer (affineEntered t)).base).value = p.x.raw.val :=
      congrArg PointAdd.Point.x coordinates
    unfold PointAffine.RISCV64.inputValue
    rw [a]
    change (readLimbs (affineEntered t).mem ((PointAffine.RISCV64.inputBuffer (affineEntered t)).base + 0#64)).value < _
    rw [BitVec.add_zero, key]
    exact p.x.lt
  · have key : (readLimbs (affineEntered t).mem ((PointAffine.RISCV64.inputBuffer (affineEntered t)).base + 32#64)).value = p.y.raw.val :=
      congrArg PointAdd.Point.y coordinates
    unfold PointAffine.RISCV64.inputValue
    rw [a]
    change (readLimbs (affineEntered t).mem ((PointAffine.RISCV64.inputBuffer (affineEntered t)).base + 32#64)).value < _
    rw [key]
    exact p.y.lt
  · have key : (readLimbs (affineEntered t).mem ((PointAffine.RISCV64.inputBuffer (affineEntered t)).base + 64#64)).value = p.z.raw.val :=
      congrArg PointAdd.Point.z coordinates
    unfold PointAffine.RISCV64.inputValue
    rw [a]
    change (readLimbs (affineEntered t).mem ((PointAffine.RISCV64.inputBuffer (affineEntered t)).base + 64#64)).value < _
    rw [key]
    exact p.z.lt

end Crypto.Secp256k1.ECDH.RISCV64
