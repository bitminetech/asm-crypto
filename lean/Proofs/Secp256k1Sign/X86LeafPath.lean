import Proofs.Secp256k1Sign.X86LeafSaved

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd (Words)
open PointAdd.X86_64 (fieldRun fieldCode FieldEffect fieldImage)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.X86_64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
attribute [local irreducible] scalarEntry scalarSetup fieldRun scalarEvents leafEvents

structure ScalarResult (base : BitVec 64) (j : Fin 9) (s t : Cpu) (v : Cell → Nat) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (scalarPC (j.val + 1))
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14
  update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 (scalarAt j).dst.offset 32
  state : ScalarState (byteView t.mem) (s.regs.get .rsp) (j.val+1) (scalarStep v j)

structure LeafStart (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (j : Fin 9) (s : Cpu) (v : Cell → Nat) (b : Cell) : Prop where
  access : ScalarAccess os base a j s
  input : LeafData (byteView (scalarEntry os j s).mem) (s.regs.get .rsp) (s.regs.get .r15) 920 j b v
  window : AuthorityWindow a (s.regs.get .rsp) 920
  table : Readable a (orderRecord (s.regs.get .r15))
  code : Crypto.X86_64.LocalReplay.loaded (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) (scalarEntry os j s)
  rights : CodeAuthority (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a
  link : canonical (base + BitVec.ofNat 64 (scalarPC (j.val+1))) = true

def leafOut (os : SignImage.X86_64.System) (j : Fin 9) (s : Cpu) := (fieldRun (fieldKind j) (scalarEntry os j s))
def leafTrace (os : SignImage.X86_64.System) (j : Fin 9) (s : Cpu) := scalarEvents os j s ++ leafEvents j (scalarEntry os j s)

structure LeafPath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (j : Fin 9) (s : Cpu) (v : Cell → Nat) (b : Cell) : Prop where
  start : LeafStart os base a j s v b
  launch : LinkedReplay (family os base) a s (scalarEvents os j s) (scalarEntry os j s)
  childCode : LeafCode os base a j (scalarEntry os j s)
  child : Crypto.X86_64.LocalReplay.Replay (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a (scalarEntry os j s) (fieldCode (fieldKind j))
    (leafEvents j (scalarEntry os j s)) (fieldRun (fieldKind j) (scalarEntry os j s))
  value : ∃ words, FieldEffect (fieldKind j) (scalarEntry os j s) (fieldRun (fieldKind j) (scalarEntry os j s)) words

variable {os base a j s v b}

theorem LeafStart.path (h : LeafStart os base a j s v b) : LeafPath os base a j s v b := by
  have pos := h.access.positions
  obtain ⟨words,eff⟩ := pos.evaluate h.input h.link
  have input := pos.field_access h.input h.link
  have child : LeafCode os base a j (scalarEntry os j s) :=
    ⟨h.code,h.rights,pos.leaf_grants h.input h.window h.table input eff.live,input,eff.live⟩
  exact ⟨h,scalar_replay h.access,child,pos.leaf_replay child,words,eff⟩

theorem LeafPath.result (h : LeafPath os base a j s v b) :
    ScalarResult base j s (leafOut os j s) v := by
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  obtain ⟨_,out⟩ := h.value
  obtain ⟨update,state⟩ := h.start.access.field_step h.start.input out
  have flags := leaf_saved (j := j) h.childCode.inputs pos.live (by rw [pos.link]; exact h.start.link)
  unfold leafOut
  exact {
    pc := out.pc.trans pos.link
    stack := by rw [out.stack,pos.stack]; bv_omega
    live := out.live
    direction := congrArg (fun z => z.2.2.2.2.2) (h.child.platform.trans h.launch.keeps_platform)
    valid := out.input.trans ((call.saved .rbp (by decide)).trans
      (prep.saved .rbp (by decide) (by decide) (by decide) (by decide)))
    winner := flags.1.trans ((call.saved .r12 (by decide)).trans
      (prep.saved .r12 (by decide) (by decide) (by decide) (by decide)))
    counter := flags.2.trans ((call.saved .r13 (by decide)).trans
      (prep.saved .r13 (by decide) (by decide) (by decide) (by decide)))
    pool := out.constants.trans ((call.saved .r15 (by decide)).trans
      (prep.saved .r15 (by decide) (by decide) (by decide) (by decide)))
    output := out.coefficient.trans ((call.saved .r14 (by decide)).trans
      (prep.saved .r14 (by decide) (by decide) (by decide) (by decide)))
    update := update
    state := state }

theorem LeafPath.public {other t v₂ b₂} (h : LeafPath os base a j s v b)
    (g : LeafPath os base other j t v₂ b₂)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    leafTrace os j s = leafTrace os j t := by
  have first := scalar_public h.start.access g.start.access sp
  have q := g.start.access.positions
  rw [← sp,← pool] at q
  have second := h.start.access.positions.leaf_public q h.childCode g.childCode
  exact congrArg₂ List.append first second

end Crypto.Secp256k1.Sign.X86_64
