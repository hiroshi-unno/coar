; ModuleID = 'adv/r22_term.c'
source_filename = "adv/r22_term.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !10 {
  %2 = alloca i32, align 4
  %3 = alloca [4 x i32], align 16
  %4 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
    #dbg_declare(ptr %3, !17, !DIExpression(), !21)
    #dbg_declare(ptr %4, !22, !DIExpression(), !23)
  store i32 0, ptr %4, align 4, !dbg !23
  br label %5, !dbg !24

5:                                                ; preds = %1, %5
  %6 = load i32, ptr %4, align 4, !dbg !25
  %7 = load i32, ptr %2, align 4, !dbg !27
  %8 = sext i32 %7 to i64, !dbg !28
  %9 = getelementptr inbounds [4 x i32], ptr %3, i64 0, i64 %8, !dbg !28
  store i32 %6, ptr %9, align 4, !dbg !29
  %10 = load i32, ptr %4, align 4, !dbg !30
  %11 = icmp ne i32 %10, 0, !dbg !31
  %12 = xor i1 %11, true, !dbg !31
  %13 = zext i1 %12 to i32, !dbg !31
  store i32 %13, ptr %4, align 4, !dbg !32
  br label %5, !dbg !24, !llvm.loop !33
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !35 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !38, !DIExpression(), !39)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !40
  store i32 %3, ptr %2, align 4, !dbg !39
  %4 = load i32, ptr %2, align 4, !dbg !41
  %5 = icmp sge i32 %4, 0, !dbg !43
  br i1 %5, label %6, label %10, !dbg !44

6:                                                ; preds = %0
  %7 = load i32, ptr %2, align 4, !dbg !45
  %8 = icmp slt i32 %7, 4, !dbg !46
  br i1 %8, label %9, label %10, !dbg !47

9:                                                ; preds = %6
  store i32 0, ptr %1, align 4, !dbg !48
  br label %12, !dbg !48

10:                                               ; preds = %6, %0
  %11 = load i32, ptr %2, align 4, !dbg !49
  call void @f(i32 noundef %11), !dbg !50
  store i32 0, ptr %1, align 4, !dbg !51
  br label %12, !dbg !51

12:                                               ; preds = %10, %9
  %13 = load i32, ptr %1, align 4, !dbg !52
  ret i32 %13, !dbg !52
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "adv/r22_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "30a1abc437290761962cf59001e5a190")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "f", scope: !1, file: !1, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{null, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "k", arg: 1, scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 12, scope: !10)
!17 = !DILocalVariable(name: "a", scope: !10, file: !1, line: 3, type: !18)
!18 = !DICompositeType(tag: DW_TAG_array_type, baseType: !13, size: 128, elements: !19)
!19 = !{!20}
!20 = !DISubrange(count: 4)
!21 = !DILocation(line: 3, column: 21, scope: !10)
!22 = !DILocalVariable(name: "v", scope: !10, file: !1, line: 3, type: !13)
!23 = !DILocation(line: 3, column: 31, scope: !10)
!24 = !DILocation(line: 3, column: 38, scope: !10)
!25 = !DILocation(line: 3, column: 57, scope: !26)
!26 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 48)
!27 = !DILocation(line: 3, column: 52, scope: !26)
!28 = !DILocation(line: 3, column: 50, scope: !26)
!29 = !DILocation(line: 3, column: 55, scope: !26)
!30 = !DILocation(line: 3, column: 65, scope: !26)
!31 = !DILocation(line: 3, column: 64, scope: !26)
!32 = !DILocation(line: 3, column: 62, scope: !26)
!33 = distinct !{!33, !24, !34}
!34 = !DILocation(line: 3, column: 68, scope: !10)
!35 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 3, type: !36, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!36 = !DISubroutineType(types: !37)
!37 = !{!13}
!38 = !DILocalVariable(name: "k", scope: !35, file: !1, line: 3, type: !13)
!39 = !DILocation(line: 3, column: 93, scope: !35)
!40 = !DILocation(line: 3, column: 97, scope: !35)
!41 = !DILocation(line: 3, column: 126, scope: !42)
!42 = distinct !DILexicalBlock(scope: !35, file: !1, line: 3, column: 126)
!43 = !DILocation(line: 3, column: 128, scope: !42)
!44 = !DILocation(line: 3, column: 133, scope: !42)
!45 = !DILocation(line: 3, column: 136, scope: !42)
!46 = !DILocation(line: 3, column: 138, scope: !42)
!47 = !DILocation(line: 3, column: 126, scope: !35)
!48 = !DILocation(line: 3, column: 143, scope: !42)
!49 = !DILocation(line: 3, column: 155, scope: !35)
!50 = !DILocation(line: 3, column: 153, scope: !35)
!51 = !DILocation(line: 3, column: 159, scope: !35)
!52 = !DILocation(line: 3, column: 169, scope: !35)
