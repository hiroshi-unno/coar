; ModuleID = 'p1_defined_nondet_string_term_true.c'
source_filename = "p1_defined_nondet_string_term_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@memory0_freeIndex = dso_local global i32 1, align 4, !dbg !0
@memory0 = dso_local global [100000 x i8] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @allocate_memory0(i32 noundef %0) #0 !dbg !20 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !24, !DIExpression(), !25)
    #dbg_declare(ptr %3, !26, !DIExpression(), !27)
  %4 = load i32, ptr @memory0_freeIndex, align 4, !dbg !28
  store i32 %4, ptr %3, align 4, !dbg !27
  %5 = load i32, ptr @memory0_freeIndex, align 4, !dbg !29
  %6 = load i32, ptr %2, align 4, !dbg !30
  %7 = add nsw i32 %5, %6, !dbg !31
  store i32 %7, ptr @memory0_freeIndex, align 4, !dbg !32
  %8 = load i32, ptr %3, align 4, !dbg !33
  ret i32 %8, !dbg !34
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__VERIFIER_nondet_String() #0 !dbg !35 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
    #dbg_declare(ptr %1, !38, !DIExpression(), !39)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !40
  store i32 %3, ptr %1, align 4, !dbg !39
  %4 = load i32, ptr %1, align 4, !dbg !41
  %5 = icmp slt i32 %4, 1, !dbg !43
  br i1 %5, label %9, label %6, !dbg !44

6:                                                ; preds = %0
  %7 = load i32, ptr %1, align 4, !dbg !45
  %8 = icmp sgt i32 %7, 1000, !dbg !46
  br i1 %8, label %9, label %10, !dbg !47

9:                                                ; preds = %6, %0
  store i32 1, ptr %1, align 4, !dbg !48
  br label %10, !dbg !49

10:                                               ; preds = %9, %6
    #dbg_declare(ptr %2, !50, !DIExpression(), !51)
  %11 = load i32, ptr %1, align 4, !dbg !52
  %12 = call i32 @allocate_memory0(i32 noundef %11), !dbg !53
  store i32 %12, ptr %2, align 4, !dbg !51
  %13 = load i32, ptr %2, align 4, !dbg !54
  %14 = load i32, ptr %1, align 4, !dbg !55
  %15 = add nsw i32 %13, %14, !dbg !56
  %16 = sub nsw i32 %15, 1, !dbg !57
  %17 = sext i32 %16 to i64, !dbg !58
  %18 = getelementptr inbounds [100000 x i8], ptr @memory0, i64 0, i64 %17, !dbg !58
  store i8 0, ptr %18, align 1, !dbg !59
  %19 = load i32, ptr %2, align 4, !dbg !60
  ret i32 %19, !dbg !61
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !62 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !63, !DIExpression(), !64)
  %4 = call i32 @__VERIFIER_nondet_String(), !dbg !65
  store i32 %4, ptr %2, align 4, !dbg !64
    #dbg_declare(ptr %3, !66, !DIExpression(), !67)
  store i32 0, ptr %3, align 4, !dbg !67
  br label %5, !dbg !68

5:                                                ; preds = %19, %0
  %6 = load i32, ptr %3, align 4, !dbg !69
  %7 = icmp slt i32 %6, 1000, !dbg !70
  br i1 %7, label %8, label %17, !dbg !71

8:                                                ; preds = %5
  %9 = load i32, ptr %2, align 4, !dbg !72
  %10 = load i32, ptr %3, align 4, !dbg !73
  %11 = add nsw i32 %9, %10, !dbg !74
  %12 = sext i32 %11 to i64, !dbg !75
  %13 = getelementptr inbounds [100000 x i8], ptr @memory0, i64 0, i64 %12, !dbg !75
  %14 = load i8, ptr %13, align 1, !dbg !75
  %15 = sext i8 %14 to i32, !dbg !75
  %16 = icmp ne i32 %15, 0, !dbg !76
  br label %17

17:                                               ; preds = %8, %5
  %18 = phi i1 [ false, %5 ], [ %16, %8 ], !dbg !77
  br i1 %18, label %19, label %22, !dbg !68

19:                                               ; preds = %17
  %20 = load i32, ptr %3, align 4, !dbg !78
  %21 = add nsw i32 %20, 1, !dbg !78
  store i32 %21, ptr %3, align 4, !dbg !78
  br label %5, !dbg !68, !llvm.loop !79

22:                                               ; preds = %17
  %23 = load i32, ptr %3, align 4, !dbg !80
  ret i32 %23, !dbg !81
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!12, !13, !14, !15, !16, !17, !18}
!llvm.ident = !{!19}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "memory0_freeIndex", scope: !2, file: !3, line: 5, type: !11, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "p1_defined_nondet_string_term_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "5bdb33935dc7f8bccf1eb253e85dab4f")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "memory0", scope: !2, file: !3, line: 4, type: !7, isLocal: false, isDefinition: true)
!7 = !DICompositeType(tag: DW_TAG_array_type, baseType: !8, size: 800000, elements: !9)
!8 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!9 = !{!10}
!10 = !DISubrange(count: 100000)
!11 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!12 = !{i32 7, !"Dwarf Version", i32 5}
!13 = !{i32 2, !"Debug Info Version", i32 3}
!14 = !{i32 1, !"wchar_size", i32 4}
!15 = !{i32 8, !"PIC Level", i32 2}
!16 = !{i32 7, !"PIE Level", i32 2}
!17 = !{i32 7, !"uwtable", i32 2}
!18 = !{i32 7, !"frame-pointer", i32 2}
!19 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!20 = distinct !DISubprogram(name: "allocate_memory0", scope: !3, file: !3, line: 6, type: !21, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !23)
!21 = !DISubroutineType(types: !22)
!22 = !{!11, !11}
!23 = !{}
!24 = !DILocalVariable(name: "size", arg: 1, scope: !20, file: !3, line: 6, type: !11)
!25 = !DILocation(line: 6, column: 26, scope: !20)
!26 = !DILocalVariable(name: "allocatedIndex", scope: !20, file: !3, line: 7, type: !11)
!27 = !DILocation(line: 7, column: 7, scope: !20)
!28 = !DILocation(line: 7, column: 24, scope: !20)
!29 = !DILocation(line: 8, column: 23, scope: !20)
!30 = !DILocation(line: 8, column: 43, scope: !20)
!31 = !DILocation(line: 8, column: 41, scope: !20)
!32 = !DILocation(line: 8, column: 21, scope: !20)
!33 = !DILocation(line: 9, column: 10, scope: !20)
!34 = !DILocation(line: 9, column: 3, scope: !20)
!35 = distinct !DISubprogram(name: "__VERIFIER_nondet_String", scope: !3, file: !3, line: 11, type: !36, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !23)
!36 = !DISubroutineType(types: !37)
!37 = !{!11}
!38 = !DILocalVariable(name: "length", scope: !35, file: !3, line: 12, type: !11)
!39 = !DILocation(line: 12, column: 7, scope: !35)
!40 = !DILocation(line: 12, column: 16, scope: !35)
!41 = !DILocation(line: 13, column: 7, scope: !42)
!42 = distinct !DILexicalBlock(scope: !35, file: !3, line: 13, column: 7)
!43 = !DILocation(line: 13, column: 14, scope: !42)
!44 = !DILocation(line: 13, column: 18, scope: !42)
!45 = !DILocation(line: 13, column: 21, scope: !42)
!46 = !DILocation(line: 13, column: 28, scope: !42)
!47 = !DILocation(line: 13, column: 7, scope: !35)
!48 = !DILocation(line: 13, column: 43, scope: !42)
!49 = !DILocation(line: 13, column: 36, scope: !42)
!50 = !DILocalVariable(name: "s", scope: !35, file: !3, line: 14, type: !11)
!51 = !DILocation(line: 14, column: 7, scope: !35)
!52 = !DILocation(line: 14, column: 28, scope: !35)
!53 = !DILocation(line: 14, column: 11, scope: !35)
!54 = !DILocation(line: 15, column: 11, scope: !35)
!55 = !DILocation(line: 15, column: 15, scope: !35)
!56 = !DILocation(line: 15, column: 13, scope: !35)
!57 = !DILocation(line: 15, column: 22, scope: !35)
!58 = !DILocation(line: 15, column: 3, scope: !35)
!59 = !DILocation(line: 15, column: 27, scope: !35)
!60 = !DILocation(line: 16, column: 10, scope: !35)
!61 = !DILocation(line: 16, column: 3, scope: !35)
!62 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 18, type: !36, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !23)
!63 = !DILocalVariable(name: "s", scope: !62, file: !3, line: 19, type: !11)
!64 = !DILocation(line: 19, column: 7, scope: !62)
!65 = !DILocation(line: 19, column: 11, scope: !62)
!66 = !DILocalVariable(name: "n", scope: !62, file: !3, line: 20, type: !11)
!67 = !DILocation(line: 20, column: 7, scope: !62)
!68 = !DILocation(line: 21, column: 3, scope: !62)
!69 = !DILocation(line: 21, column: 10, scope: !62)
!70 = !DILocation(line: 21, column: 12, scope: !62)
!71 = !DILocation(line: 21, column: 19, scope: !62)
!72 = !DILocation(line: 21, column: 30, scope: !62)
!73 = !DILocation(line: 21, column: 34, scope: !62)
!74 = !DILocation(line: 21, column: 32, scope: !62)
!75 = !DILocation(line: 21, column: 22, scope: !62)
!76 = !DILocation(line: 21, column: 37, scope: !62)
!77 = !DILocation(line: 0, scope: !62)
!78 = !DILocation(line: 21, column: 44, scope: !62)
!79 = distinct !{!79, !68, !78}
!80 = !DILocation(line: 22, column: 10, scope: !62)
!81 = !DILocation(line: 22, column: 3, scope: !62)
