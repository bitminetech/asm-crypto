import Proofs.P256Sign.X86PowerPath
import Proofs.P256Sign.X86PointContext

namespace Crypto.P256.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents

structure ScalarContext (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (sp pool : BitVec 64) (s : Cpu) : Prop where
  point : PointContext os base a sp s
  data : PowerData (byteView s.mem) sp pool (base + 0x23b8#64) 920
  table : Crypto.Secp256k1.ModPow.X86_64.Readable (orderRecord pool) a
  exponent : Crypto.Secp256k1.ModPow.X86_64.Readable ⟨(base + 0x23b8#64),32⟩ a
  target : ∀ j, canonical (base + destination os (armX86Operation (scalarSite16 j))) = true
  link : ∀ j : Fin 9, canonical (base + BitVec.ofNat 64 (scalarPC (j.val + 1))) = true
  code : ∀ j, (scalarAt j).right ≠ none → Crypto.X86_64.LocalReplay.loaded (PointAdd.X86_64.fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) s
  rights : ∀ j, (scalarAt j).right ≠ none → Crypto.Poly1305.X86_64.CodeAuthority (PointAdd.X86_64.fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a

variable {os base a sp pool v b} {j : Fin 9} {s t : Cpu}

theorem ScalarContext.transfer (h : ScalarContext os base a sp pool s)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    ScalarContext os base a sp pool t := by
  refine ⟨h.point.transfer same,h.data.transport same,h.table,h.exponent,h.target,h.link,?_,h.rights⟩
  intro j hj
  have rights := h.rights j hj
  exact stable_code same h.point.mul.window ⟨rights.code,rights.separate⟩ (h.code j hj)

theorem ScalarContext.access (h : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (scalarPC j.val)) :
    ScalarAccess os base a j s := by
  rw [(scalar_offsets j).1] at pc
  refine ⟨pc,h.point.code,live,h.target j,?_⟩
  intro p byte
  obtain ⟨k,hk,rfl⟩ := byte
  have fit := h.data.shape.space.stack 0 8 (by decide)
  rw [Space.link_slot] at fit
  exact h.point.mul.window.output _ (fit.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ fit.1 k hk))

theorem ScalarContext.enter (h : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (access : ScalarAccess os base a j s) :
    ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) (scalarEntry os j s) := by
  exact h.transfer (access.stable h.data.shape.space)

theorem ScalarContext.leaf (h : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (access : ScalarAccess os base a j s) (state : ScalarState (byteView s.mem) (s.regs.get .rsp) j.val v)
    (right : (scalarAt j).right = some b) :
    LeafStart os base a j s v b := by
  have child := h.enter access
  have ne : (scalarAt j).right ≠ none := by rw [right]; simp
  exact ⟨access,⟨child.data.shape,child.data.literal,access.values state,right⟩,child.point.mul.window,
    ⟨child.table.extent,child.table.read⟩,child.code j ne,child.rights j ne,h.link j⟩

theorem ScalarContext.power (h : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (access : ScalarAccess os base a 6 s) (state : ScalarState (byteView s.mem) (s.regs.get .rsp) 6 v) :
    PowerStart os base a s v := by
  have child := h.enter access
  exact ⟨access,state,child.point.affine,child.data,child.table,child.exponent,h.link 6⟩

end Crypto.P256.Sign.X86_64
