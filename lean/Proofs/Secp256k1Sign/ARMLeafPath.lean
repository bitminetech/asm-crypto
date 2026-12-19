import Proofs.Secp256k1Sign.ARMLeafSaved

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd (Words)
open PointAdd.ARM64 (fieldRun fieldCode FieldEffect)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
attribute [local irreducible] scalarEntry scalarSetup fieldRun scalarEvents leafEvents

structure ScalarResult (base : BitVec 64) (j : Fin 9) (s t : State) (v : Cell → Nat) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (scalarPC (j.val + 1))
  stack : t.sp = s.sp
  live : t.status = .Running
  valid : t.readReg64 .x22 = s.readReg64 .x22
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18
  update : BufferUpdate s.mem t.mem (s.sp) 928 (scalarAt j).dst.offset 32
  state : ScalarState t.mem (s.sp) (j.val+1) (scalarStep v j)
  window : NativeWindow t.mem (s.sp) 928

structure LeafStart (os : SignImage.ARM64.System) (base : BitVec 64) (j : Fin 9) (s : State) (v : Cell → Nat) (b : Cell) : Prop where
  access : ScalarAccess os base j s
  input : LeafData (scalarEntry os j s).mem (s.sp) (s.readReg64 .x26) 928 j b v
  window : NativeWindow (scalarEntry os j s).mem (s.sp) 928
  table : Readable (scalarEntry os j s).mem (orderRecord (s.readReg64 .x26))
  code : (leafImage os base j).CodeLoaded (scalarEntry os j s).mem

def leafOut (os : SignImage.ARM64.System) (j : Fin 9) (s : State) := (fieldRun (fieldKind j) (scalarEntry os j s))
def leafTrace (os : SignImage.ARM64.System) (j : Fin 9) (s : State) := scalarEvents os j s ++ leafEvents j (scalarEntry os j s)

structure LeafPath (os : SignImage.ARM64.System) (base : BitVec 64) (j : Fin 9) (s : State) (v : Cell → Nat) (b : Cell) : Prop where
  start : LeafStart os base j s v b
  launch : LinkedExecution (program os base) s (scalarEvents os j s) (scalarEntry os j s)
  child : Crypto.Poly1305.ARM64.Replay (leafImage os base j) (scalarEntry os j s) (fieldCode (fieldKind j))
    (leafEvents j (scalarEntry os j s)) (fieldRun (fieldKind j) (scalarEntry os j s))
  value : ∃ words, FieldEffect (fieldKind j) (scalarEntry os j s) (fieldRun (fieldKind j) (scalarEntry os j s)) words

variable {os base j s v b}

theorem LeafStart.path (h : LeafStart os base j s v b) : LeafPath os base j s v b := by
  have pos := h.access.positions
  obtain ⟨words,eff⟩ := pos.evaluate h.input h.window h.table
  exact ⟨h,scalar_replay h.access,pos.leaf_replay h.code eff,words,eff⟩

theorem LeafPath.result (h : LeafPath os base j s v b) :
    ScalarResult base j s (leafOut os j s) v := by
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  obtain ⟨_,out⟩ := h.value
  obtain ⟨update,state⟩ := h.start.access.field_step h.start.input out
  unfold leafOut
  exact {
    pc := out.pc.trans pos.link
    stack := out.stack.trans pos.stack
    live := out.live.trans pos.live
    valid := (out.nonvolatile.regs 22 (by decide)).trans ((call.saved 22 (by decide)).trans
      (prep.saved 22 (by decide)))
    winner := (out.nonvolatile.regs 23 (by decide)).trans ((call.saved 23 (by decide)).trans
      (prep.saved 23 (by decide)))
    counter := (out.nonvolatile.regs 24 (by decide)).trans ((call.saved 24 (by decide)).trans
      (prep.saved 24 (by decide)))
    pool := (out.nonvolatile.regs 26 (by decide)).trans ((call.saved 26 (by decide)).trans
      (prep.saved 26 (by decide)))
    output := (out.nonvolatile.regs 21 (by decide)).trans ((call.saved 21 (by decide)).trans
      (prep.saved 21 (by decide)))
    platform := (out.nonvolatile.regs 18 (by decide)).trans ((call.saved 18 (by decide)).trans
      (prep.saved 18 (by decide)))
    update := update
    state := state
    window := leaf_window h.child h.start.window }

theorem LeafPath.public {t v₂ b₂} (h : LeafPath os base j s v b)
    (g : LeafPath os base j t v₂ b₂)
    (sp : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    leafTrace os j s = leafTrace os j t := by
  have first := scalar_public h.start.access g.start.access sp
  have q := g.start.access.positions
  rw [← sp,← pool] at q
  have second := h.start.access.positions.leaf_public q h.child g.child
  exact congrArg₂ List.append first second

end Crypto.Secp256k1.Sign.ARM64
