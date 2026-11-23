; ModuleID = 'private_loop_beside_error_false.c'
source_filename = "private_loop_beside_error_false.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@p = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @spin(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  br label %3, !dbg !22

3:                                                ; preds = %1, %3
  %4 = load i32, ptr @p, align 4, !dbg !23
  %5 = add i32 %4, 1, !dbg !25
  store i32 %5, ptr @p, align 4, !dbg !26
  br label %3, !dbg !22, !llvm.loop !27
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !29 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !33, !DIExpression(), !37)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @spin, ptr noundef null) #3, !dbg !38
  call void @reach_error(), !dbg !39
  ret i32 0, !dbg !40
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p", scope: !2, file: !3, line: 7, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "private_loop_beside_error_false.c", directory: ".", checksumkind: CSK_MD5, checksum: "c949c875d1e75effdd7acabc1538832b")
!4 = !{!0}
!5 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "spin", scope: !3, file: !3, line: 8, type: !16, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 8, type: !18)
!21 = !DILocation(line: 8, column: 18, scope: !15)
!22 = !DILocation(line: 9, column: 3, scope: !15)
!23 = !DILocation(line: 10, column: 9, scope: !24)
!24 = distinct !DILexicalBlock(scope: !15, file: !3, line: 9, column: 13)
!25 = !DILocation(line: 10, column: 11, scope: !24)
!26 = !DILocation(line: 10, column: 7, scope: !24)
!27 = distinct !{!27, !22, !28}
!28 = !DILocation(line: 11, column: 3, scope: !15)
!29 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 14, type: !30, scopeLine: 14, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!30 = !DISubroutineType(types: !31)
!31 = !{!32}
!32 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!33 = !DILocalVariable(name: "t", scope: !29, file: !3, line: 15, type: !34)
!34 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !35, line: 27, baseType: !36)
!35 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!36 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!37 = !DILocation(line: 15, column: 13, scope: !29)
!38 = !DILocation(line: 16, column: 3, scope: !29)
!39 = !DILocation(line: 17, column: 3, scope: !29)
!40 = !DILocation(line: 18, column: 3, scope: !29)
