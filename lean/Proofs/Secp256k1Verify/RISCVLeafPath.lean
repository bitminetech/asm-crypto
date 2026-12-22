import Proofs.Secp256k1Verify.RISCVLeafSaved

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order same_limbs)
open Crypto.P256.ModAdd (Words)
open PointAdd.RISCV64 (fieldRun fieldCode FieldEffect fieldImage)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
attribute [local irreducible] scalarEntry scalarSetup fieldRun scalarEvents leafEvents

structure ScalarResult (base : BitVec 64) (j : Fin 8) (s t : CPU) (v : Cell → Nat) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (scalarPC (j.val + 1))
  stack : t.reg 2 = s.reg 2
  valid : t.reg 22 = s.reg 22
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  prior : t.reg 23 = s.reg 23
  update : BufferUpdate s.mem t.mem (s.reg 2) 992 (scalarAt j).dst.offset 32
  state : ScalarState t.mem (s.reg 2) (j.val+1) (scalarStep v j)
  window : NativeWindow t.mem (s.reg 2) 992

structure LeafStart (base : BitVec 64) (j : Fin 8) (s : CPU) (v : Cell → Nat) (b : Cell) : Prop where
  access : ScalarAccess base j s
  input : LeafData (scalarEntry j s).mem (s.reg 2) (s.reg 25) 992 j b v
  window : NativeWindow (scalarEntry j s).mem (s.reg 2) 992
  table : Readable (scalarEntry j s).mem (orderRecord (s.reg 25))
  code : loaded (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) (scalarEntry j s)
  exec : CodeGrants (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) (scalarEntry j s)
  aligned : base.toNat % 2 = 0

def leafOut (j : Fin 8) (s : CPU) := (fieldRun (fieldKind j) (scalarEntry j s))
def leafTrace (j : Fin 8) (s : CPU) := scalarEvents j s ++ leafEvents j (scalarEntry j s)

structure LeafPath (base : BitVec 64) (j : Fin 8) (s : CPU) (v : Cell → Nat) (b : Cell) : Prop where
  start : LeafStart base j s v b
  launch : Replay (program base) s (scalarEvents j s) (scalarEntry j s)
  child : Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) (scalarEntry j s)
    (leafEvents j (scalarEntry j s)) (fieldRun (fieldKind j) (scalarEntry j s))
  value : ∃ words, FieldEffect (fieldKind j) (scalarEntry j s) (fieldRun (fieldKind j) (scalarEntry j s)) words

variable {base j s v b}

theorem LeafStart.path (h : LeafStart base j s v b) : LeafPath base j s v b := by
  have pos := h.access.positions
  obtain ⟨words,eff⟩ := pos.evaluate h.input h.aligned
  have grants := pos.leaf_grants h.input h.window h.table
  exact ⟨h,scalar_replay h.access,pos.leaf_replay h.code h.exec grants,words,eff⟩

theorem LeafPath.result (h : LeafPath base j s v b) :
    ScalarResult base j s (leafOut j s) v := by
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  obtain ⟨_,out⟩ := h.value
  obtain ⟨update,state⟩ := h.start.access.field_step h.start.input out
  obtain ⟨output,win,count,vld,prior,pool⟩ := leaf_saved (j := j) (pos.field_access h.start.input h.start.aligned)
  unfold leafOut
  exact {
    pc := out.pc.trans pos.link
    stack := out.stack.trans pos.stack
    valid := vld.trans ((call.saved 22 (by decide)).trans
      (prep.saved 22 (by decide)))
    winner := win.trans ((call.saved 20 (by decide)).trans
      (prep.saved 20 (by decide)))
    counter := count.trans ((call.saved 21 (by decide)).trans
      (prep.saved 21 (by decide)))
    pool := pool.trans ((call.saved 25 (by decide)).trans
      (prep.saved 25 (by decide)))
    output := output.trans ((call.saved 19 (by decide)).trans
      (prep.saved 19 (by decide)))
    prior := prior.trans ((call.saved 23 (by decide)).trans
      (prep.saved 23 (by decide)))
    update := update
    state := state
    window := leaf_window h.child h.start.window }

theorem LeafPath.public {t v₂ b₂} (h : LeafPath base j s v b)
    (g : LeafPath base j t v₂ b₂)
    (sp : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    leafTrace j s = leafTrace j t := by
  have first := scalar_public h.start.access g.start.access
  have q := g.start.access.positions
  rw [← sp,← pool] at q
  have second := h.start.access.positions.leaf_public q
  exact congrArg₂ List.append first second

end Crypto.Secp256k1.Verify.RISCV64
