import Proofs.BlsG2Compress.X86ADXAffineMemory
import Proofs.BlsG2Affine.X86Paired

namespace Crypto.BlsG2Compress.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice frame_base_end)
open Crypto.Keccak256 (byteLength)

def affineEntry (s : Cpu) := entered .affine (headEnd s)
def affineFrame (s : Cpu) : Region := regionSlice (frame s) 0 1512

structure AffineEntry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = Callee.affine.base base
  live : s.ms = none
  input : s.regs.get .rdi = (input c.cpu).base
  output : s.regs.get .rsi = (affineArea c.cpu).base
  stack : s.regs.get .rsp = (nestedLink c.cpu).base
  link : s.mem.readSize .q (s.regs.get .rsp) = Callee.affine.resume base
  loaded : ∀ i : Image, loaded i.bytes (i.address base c.cpu) s
  stable : Readonly base c.cpu s

theorem affine_prefix {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu
      (wrapperEvents head c.cpu ++ wrapperEvents Callee.affine.arguments (headEnd c.cpu) ++
        [callEvent .affine base (stack (headEnd c.cpu))]) (affineEntry c.cpu) := by
  obtain ⟨seen, head, rfl⟩ := prefix_replay c
  have call := call_replay c .affine (head_effect c).1
    (head.keeps_code (c.codeRights .wrapper) (c.loaded .wrapper))
  rw [List.append_assoc]
  exact head.append call

theorem affine_entry {base : Val} (c : Invocation base) : AffineEntry c (affineEntry c.cpu) := by
  have start := (head_effect c).1
  have g := enter_effect .affine base (headEnd c.cpu) start.pc start.live (c.childCanonical .affine)
  have route := affine_prefix c
  refine ⟨g.pc, g.live, g.first.trans start.input, ?_, ?_, link_read .affine c start,
    fun i => route.keeps_code (c.codeRights i) (c.loaded i), keeps_readonly c route⟩
  · rw [affineEntry, g.second]
    change stack (headEnd c.cpu) = _
    rw [start.stack, affine_area_eq]
  · rw [affineEntry, g.stack]
    change stack (headEnd c.cpu) - 8#64 = _
    rw [start.stack, nested_link_eq, BitVec.sub_sub]
    rfl

structure AffineGeometry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  input : Crypto.BlsG2Affine.X86_64.inputArea s = input c.cpu
  output : Crypto.BlsG2Affine.X86_64.outputArea s = affineArea c.cpu
  incoming : Crypto.BlsG2Affine.X86_64.incoming s = nestedLink c.cpu
  frame : Crypto.BlsG2Affine.X86_64.frame s = affineFrame c.cpu
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  stackAvailable : 1512 ≤ (s.regs.get .rsp).toNat

theorem affine_geometry {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    AffineGeometry c s := by
  have room := c.stackAvailable
  have aligned := c.stackAlign
  have finish :
      (stack c.cpu - 272#64).toNat + 272 = (stack c.cpu).toNat := frame_base_end _ _ (by omega)
  have sp : s.regs.get .rsp = stack c.cpu - 272#64 := by
    rw [e.stack, nested_link_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (⟨s.regs.get .rdi, 288⟩ : Region) = _
    rw [e.input]
    rfl
  · change (⟨s.regs.get .rsi, 192⟩ : Region) = _
    rw [e.output, affine_area_eq]
  · change (⟨s.regs.get .rsp, 8⟩ : Region) = _
    rw [sp, nested_link_eq]
  · change (⟨s.regs.get .rsp - 1512#64,1512⟩ : Region) =
      ⟨stack c.cpu - 1784#64 + 0#64,1512⟩
    rw [sp, BitVec.sub_sub, BitVec.add_zero]
    rfl
  · rw [sp]
    omega
  · rw [sp]
    omega

private theorem affine_address_pc {s t : Cpu} (pc : s.rip = t.rip)
    (i : Crypto.BlsG2Affine.X86_64.Image) : i.address s = i.address t := by
  cases i with
  | wrapper => exact pc
  | multiply r =>
    cases r <;> simp [Crypto.BlsG2Affine.X86_64.Image.address, Crypto.BlsG2Affine.X86_64.anchor,
      Crypto.BlsFp2Mul.X86_64.Image.address, pc]
  | square r =>
    cases r <;> simp [Crypto.BlsG2Affine.X86_64.Image.address, Crypto.BlsG2Affine.X86_64.anchor,
      Crypto.BlsFp2Square.X86_64.Image.address, pc]
  | inverse r =>
    simpa [Crypto.BlsG2Affine.X86_64.Image.address, Crypto.BlsG2Affine.X86_64.inverseBase,
      Crypto.BlsG2Affine.X86_64.anchor, pc]

theorem affine_image_address {origin s : Cpu} {base : Val}
    (pc : s.rip = Callee.affine.base base) (i : Crypto.BlsG2Affine.X86_64.Image) :
    i.address s = (Image.affine i).address base origin :=
  affine_address_pc (t := affineAnchor base origin) pc i

theorem affine_inverse_address {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.X86_64.inverseBase s = inverseAddress base := by
  unfold Crypto.BlsG2Affine.X86_64.inverseBase Crypto.BlsG2Affine.X86_64.anchor inverseAddress
  rw [e.pc]

end Crypto.BlsG2Compress.X86_64.ADX
